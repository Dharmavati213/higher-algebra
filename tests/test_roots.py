"""Worker branches own leaves. Only the combined revision exports them."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from tools import changes, roots


class ParallelRoots(unittest.TestCase):
    def git(self, *args):
        return subprocess.check_output(
            ["git", "-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
             "-c", "commit.gpgSign=false", "-c", "core.hooksPath=disabled-hooks",
             "-c", "core.autocrlf=false", *args], cwd=self.repo, encoding="utf-8").strip()

    def generate(self, *args):
        subprocess.run([sys.executable, "-B", "tools/roots.py", *args],
                       cwd=self.repo, check=True)

    def commit(self):
        self.git("add", ".")
        self.git("commit", "-qm", "fixture")

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name).resolve() / "combined"
        self.repo.mkdir()
        self.git("init", "-q")
        (self.repo / "tools").mkdir()
        for name in ("Audit.lean", "Correspondence.lean", "roots.py"):
            shutil.copy(roots.REPO / "tools" / name, self.repo / "tools")
        shutil.copy(roots.REPO / ".gitignore", self.repo)
        self.lib = self.repo / "HigherAlgebra" / "Subject"
        self.lib.mkdir(parents=True)
        (self.lib / "Old.lean").write_text("-- old\n")
        self.generate("--write")
        self.commit()
        self.base = self.git("rev-parse", "HEAD")

    def test_two_workers_merge_without_generated_diff(self):
        workers = {n: self.repo.parent / n for n in ("Alpha", "Beta")}
        for name, tree in workers.items():
            self.git("worktree", "add", "-q", "-b", name, str(tree), self.base)
        for name, tree in workers.items():
            path = f"HigherAlgebra/Subject/{name}.lean"
            peer = next(n for n in workers if n != name)
            (tree / path).write_text("-- new\n")
            self.git("-C", str(tree), "add", path)
            self.git("-C", str(tree), "commit", "-qm", "fixture")
            roots.worker_check(tree, self.base)
            audit, _ = roots.worker_auditors(tree)
            self.assertNotIn(f"HigherAlgebra.Subject.{peer}", (tree / audit).read_text())
            self.assertEqual(self.git("-C", str(tree), "status", "--porcelain"), "")
            report = changes.inspect(tree, self.base, "library", owned=[path],
                                     reserved=[f"HigherAlgebra/Subject/{peer}.lean"])
            self.assertEqual(report["violations"], [])
            self.assertEqual([c["path"] for c in report["changes"]], [path])
        self.git("merge", "--ff-only", "-q", "Beta")
        self.git("merge", "--no-edit", "Alpha")
        roots.worker_check(self.repo, self.base)
        self.generate("--write")
        self.generate("--check")
        self.assertEqual(self.git("diff", "--name-only"), "HigherAlgebra.lean")
        public = self.repo / "HigherAlgebra.lean"
        self.assertEqual(public.read_text().splitlines()[1:], [
            "import HigherAlgebra.Subject.Alpha", "import HigherAlgebra.Subject.Beta",
            "import HigherAlgebra.Subject.Old"])
        self.commit()
        (self.lib / "Old.lean").unlink()
        audit, _ = roots.worker_auditors(self.repo)
        self.assertNotIn("HigherAlgebra.Subject.Old", (self.repo / audit).read_text(encoding="utf-8"))
        self.generate("--write")
        self.assertNotIn("HigherAlgebra.Subject.Old", public.read_text())

    def test_subject_paths_and_source_paths(self):
        for parts in (("Defs",), ("Defs", "Thing"), ("Topic", "Defs", "Helper"),
                      ("Topic", "defs"), ("Ch01", "S01", "I009"), ("AppA", "Topic"),
                      ("Topic", "Chapter3", "Basic")):
            with self.subTest(parts=parts), self.assertRaises(ValueError):
                roots.library_scope(parts)
        self.assertEqual(roots.library_scope(("Topic", "Small", "Defs")), "definitions")
        self.assertEqual(roots.library_scope(("Topic", "Basic")), "library")
        for layer in ("HASpec", "HABook"):
            path = self.repo / layer / "Ch01/S01/S01/I009.lean"
            path.parent.mkdir(parents=True)
            path.touch()
            app = self.repo / layer / "AppA/S01/I002.lean"
            app.parent.mkdir(parents=True)
            app.touch()
            self.assertEqual(list(roots.leaves(self.repo, layer)),
                             [layer + ".Ch01.S01.S01.I009", layer + ".AppA.S01.I002"])

    def test_inconsistent_case(self):
        # Use distinct filenames so this also works on case-insensitive hosts.
        (self.lib / "Functor.lean").touch()
        (self.lib / "functor").mkdir()
        (self.lib / "functor/Basic.lean").touch()
        with self.assertRaisesRegex(ValueError, "casing"):
            roots.worker_auditors(self.repo)

    def test_input_guard(self):
        path = self.repo / "HigherAlgebra.lean"
        original = path.read_bytes()
        path.write_text("-- accidental\n")
        with self.assertRaisesRegex(ValueError, "HigherAlgebra.lean"):
            roots.worker_check(self.repo, self.base)
        self.git("add", "HigherAlgebra.lean")
        path.write_bytes(original)
        with self.assertRaisesRegex(ValueError, "HigherAlgebra.lean"):
            roots.worker_check(self.repo, self.base)
        self.git("add", "HigherAlgebra.lean")
        (self.repo / "catalog").mkdir()
        (self.repo / "catalog/items.csv").touch()
        (self.repo / "lake-manifest.json").touch()
        with self.assertRaisesRegex(ValueError, "catalog/items.csv.*lake-manifest"):
            roots.worker_check(self.repo, self.base)
        self.commit()
        with self.assertRaisesRegex(ValueError, "catalog/items.csv"):
            roots.worker_check(self.repo, self.base)
