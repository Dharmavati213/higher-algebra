"""Synthetic compiled graph for planning concurrent changes."""
import json
from pathlib import Path
import tempfile
import unittest

from tools import impact


class ImpactTests(unittest.TestCase):
    defs = "HigherAlgebra.Example.Defs"
    api = "HigherAlgebra.Example.Basic"

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            (self.root / name).touch()
        (self.root / ".lake").mkdir()
        self.graph = {self.defs: [], self.api: [self.defs], "HASpec.A": [self.defs],
                      "HASpec.B": ["HASpec.A"], "HABook.A": [self.api, "HASpec.A"],
                      "HigherAlgebra.Other.Basic": []}
        self.rows = [dict(ref="a", spec_module="HASpec.A", book_module="HABook.A"),
                     dict(ref="b", spec_module="HASpec.B", book_module="")]
        for name in self.graph:
            path = self.root.joinpath(*name.split(".")).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.touch()
        self.save()

    def save(self, passed=True):
        def write(name, value):
            (self.root / f".lake/ha-{name}.json").write_text(json.dumps(value), encoding="utf-8")
        write("imports", list(self.graph.items()))
        write("correspondence", self.rows)
        write("status", dict(passed=passed, impact_digest=impact.fingerprint(self.root)))

    def test_transitive_and_proof_only(self):
        changes = impact.lookup(self.root, [self.defs])
        self.assertEqual(changes["direct_consumers"], ["HASpec.A", self.api])
        self.assertEqual(changes["consumers"], ["HABook.A", "HASpec.A", "HASpec.B", self.api])
        self.assertEqual(changes["spec_refs"], ["a", "b"])
        self.assertEqual(changes["proof_refs"], ["a"])
        self.assertEqual(impact.lookup(self.root, [self.api])["spec_refs"], [])
        self.assertEqual(impact.lookup(self.root, [self.api])["proof_refs"], ["a"])
        self.graph["HigherAlgebra"] = [self.defs, self.api]
        self.save()
        self.assertEqual(impact.lookup(self.root, [self.defs]), changes)
        both = impact.lookup(self.root, [self.api, self.defs, self.api])
        self.assertEqual(both["direct_consumers"], ["HABook.A", "HASpec.A"])
        self.assertEqual(both["proof_refs"], ["a"])

    def test_stale_reports(self):
        for name in ("HigherAlgebra/Example/Defs.lean", "HigherAlgebra/Example/New.lean",
                     "lake-manifest.json", ".lake/ha-imports.json", ".lake/ha-correspondence.json"):
            self.save()
            (self.root / name).write_bytes(b"changed")
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "stale"):
                impact.lookup(self.root, [self.defs])

    def test_incomplete_reports(self):
        with self.assertRaisesRegex(ValueError, "unknown"):
            impact.lookup(self.root, ["HigherAlgebra.Missing"])
        self.save(passed=False)
        with self.assertRaisesRegex(ValueError, "verification"):
            impact.lookup(self.root, [self.api])
        self.rows.pop()
        self.save()
        with self.assertRaisesRegex(ValueError, "incomplete HASpec"):
            impact.lookup(self.root, [self.api])
        del self.graph[self.defs]
        self.save()
        with self.assertRaisesRegex(ValueError, "incomplete compiled"):
            impact.lookup(self.root, [self.api])
