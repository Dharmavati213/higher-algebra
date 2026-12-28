import json
from pathlib import Path
import subprocess
import tempfile
import unittest
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import changes


class ChangesTest(unittest.TestCase):
    item = "metadata/1.2.3.4.json"

    def write(self, path, value):
        file = self.root / path
        file.parent.mkdir(exist_ok=True, parents=True)
        file.write_text(value, encoding="utf-8")

    def git(self, *args):
        return changes.git(self.root, *args).strip()

    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name)
        self.git("init", "--quiet")
        self.data = dict(ref="1.2.3.4", spec="HASpec.X", state="reviewed",
                         review={"url": "https://example.invalid", "sha256": "0" * 64})
        self.write(self.item, json.dumps(self.data))
        self.write(".gitignore", ".lake/\n")
        self.write("HASpec/Base.lean", "-- fixture\n")
        self.write("HigherAlgebra/Subject/Part/Defs.lean", "-- fixture\n")
        self.git("add", ".")
        self.git("-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
                 "-c", "commit.gpgSign=false", "-c", "core.hooksPath=disabled-hooks",
                 "commit", "--quiet", "-m", "fixture")
        self.base = self.git("rev-parse", "HEAD")

    def violations(self, role):
        return changes.inspect(self.root, self.base, role)["violations"]

    def test_triage_only_assigned_sheets(self):
        path = "triage/section-1.1.csv"
        self.write(path, "fixture")
        with self.assertRaisesRegex(ValueError, "owned"):
            self.violations("triage")
        self.assertEqual(self.violations("proof"), [path])
        self.assertEqual(self.violations("statement"), [path])
        def check(**kw):
            return changes.inspect(self.root, self.base, "triage", owned=[path], **kw)["violations"]
        self.assertEqual(check(), [])
        self.assertEqual(check(reserved=[path]), [path])
        self.write("triage/edition.txt", "new")
        self.write("triage/section-2.1.csv", "fixture")
        self.assertEqual(check(), ["triage/edition.txt", "triage/section-2.1.csv"])

    def test_proof(self):
        self.write("HABook/Item.lean", "")
        self.write("HigherAlgebra/Subject/API.lean", "")
        self.write(".lake/out", "")
        self.write(self.item, json.dumps(dict(self.data, state="linked", proof="HABook.X")))
        self.assertEqual(self.violations("proof"), [])
        self.assertIn(self.item, self.violations("statement"))
        self.data["review"]["sha256"] = "1" * 64
        self.write(self.item, json.dumps(dict(self.data, state="linked", proof="HABook.X")))
        self.assertEqual(self.violations("proof"), [self.item])

    def test_statement(self):
        self.write("HASpec/New.lean", "")
        other = "metadata/A.1.2.json"
        self.write(other, json.dumps(dict(ref="A.1.2", spec="HASpec.Y", state="draft")))
        self.assertEqual(self.violations("statement"), [])
        self.assertEqual(self.violations("proof"), ["HASpec/New.lean", other])
        self.write(other, json.dumps(dict(ref="A.1.2", proof="X", state="linked")))
        self.assertEqual(self.violations("statement"), [other])
        self.assertIn(other, self.violations("proof"))

    def test_scopes_and_deletion(self):
        self.write("HigherAlgebra/Subject/Part/Defs.lean", "-- change\n")
        self.git("add", "HigherAlgebra")
        for f in ["HASpec.lean", "HigherAlgebra/Defs.lean", "tools/check.py",
                  "lakefile.toml", "catalog/items.csv"]:
            self.write(f, "")
        (self.root / self.item).unlink()
        self.assertEqual(len(self.violations("proof")), 7)
        self.assertEqual(len(self.violations("statement")), 7)
        self.assertEqual(self.violations("integration"), [])

    def test_two_workers_and_provider(self):
        defs = "HigherAlgebra/Subject/Part/Defs.lean"
        api = "HigherAlgebra/Subject/Basic.lean"
        other = "HigherAlgebra/Subject/Other.lean"
        # Reserve individual leaves before either participant edits anything.
        def check(role, *mine, peer=()):
            return changes.inspect(self.root, self.base, role, owned=mine, reserved=peer)

        self.assertEqual(check("library", api, peer=[other])["violations"], [])
        self.assertEqual(check("library", api, peer=[api.lower()])["conflicts"], [api])
        self.assertEqual(check("proof", defs)["violations"], [defs])
        self.assertEqual(check("definitions", api)["violations"], [api])
        self.assertEqual(check("proof", self.item, peer=[self.item])["conflicts"], [self.item])
        with self.assertRaisesRegex(ValueError, "explicit"):
            check("definitions")
        self.write(defs, "-- new shared definition\n")
        self.assertEqual(check("definitions", defs)["violations"], [])
        self.assertEqual(self.violations("proof"), [defs])
        self.assertEqual(self.violations("library"), [defs])
        self.write(api, "-- API\n")
        self.assertEqual(check("definitions", defs)["outside_assignment"], [api])
        self.write(other, "-- outside\n")
        report = check("library", api, peer=[other])
        self.assertEqual(report["conflicts"], [other])
        self.assertEqual(report["violations"], sorted([defs, other]))

    def test_layout_does_not_grant_unintended_access(self):
        for path in ("HigherAlgebra/Defs.lean", "HigherAlgebra/Defs/Basic.lean",
                     "HigherAlgebra/X/defs.lean", "HigherAlgebra/Ch01/Basic.lean"):
            with self.subTest(path=path):
                self.assertEqual(changes.file_scope(path), "integration")
        for path in ("../foo", "a/**", "a\\b", "./x", "/x", "a//b", "."):
            with self.subTest(path=path), self.assertRaises(ValueError):
                changes.paths([path])

    def test_fail_closed(self):
        with self.assertRaises(ValueError):
            changes.inspect(self.root, "HEAD", "proof")
        self.write(self.item, '{"ref":"1.2.3.4","ref":"1.2.3.4"}')
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.violations("proof")
        command = [sys.executable, changes.__file__, "--repo", str(self.root),
                   "--role", "proof", "--base", self.base]
        result = subprocess.run(command, stdout=subprocess.PIPE)
        self.assertEqual(result.returncode, 2)
        self.assertIn("error", json.loads(result.stdout))
