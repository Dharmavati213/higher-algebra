"""Worker branches own leaves. Only the combined revision exports them."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from tools import roots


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
        self.repo = Path(tmp.name).resolve()
        self.git("init", "-q")
        (self.repo / "tools").mkdir()
        for name in ("Audit.lean", "Correspondence.lean", "roots.py"):
            shutil.copy(roots.REPO / "tools" / name, self.repo / "tools")
        shutil.copy(roots.REPO / ".gitignore", self.repo)
        self.lib = self.repo / "HigherAlgebra"
        self.lib.mkdir()
        (self.lib / "Old.lean").write_text("-- old\n")
        self.generate("--write")
        self.commit()
        self.base = self.git("rev-parse", "HEAD")

    def test_two_workers_merge_without_generated_diff(self):
        for name in ("Alpha", "Beta"):
            self.git("switch", "-qc", name, self.base)
            (self.lib / (name + ".lean")).write_text("-- new\n")
            self.commit()
            roots.worker_check(self.repo, self.base)
            roots.worker_auditors(self.repo)
            self.assertEqual(self.git("status", "--porcelain"), "")
            self.assertEqual(self.git("diff", "--name-only", self.base),
                             f"HigherAlgebra/{name}.lean")
        self.git("merge", "--no-edit", "Alpha")
        roots.worker_check(self.repo, self.base)
        self.generate("--write")
        self.generate("--check")
        self.assertEqual(self.git("diff", "--name-only"), "HigherAlgebra.lean")
        public = self.repo / "HigherAlgebra.lean"
        self.assertEqual(public.read_text().splitlines()[1:], [
            "import HigherAlgebra.Alpha", "import HigherAlgebra.Beta", "import HigherAlgebra.Old"])
        self.commit()
        (self.lib / "Old.lean").unlink()
        audit, _ = roots.worker_auditors(self.repo)
        self.assertNotIn("HigherAlgebra.Old", (self.repo / audit).read_text(encoding="utf-8"))
        self.generate("--write")
        self.assertNotIn("HigherAlgebra.Old", public.read_text())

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
