"""Offline lock tests. Never update Lake or touch real checkouts."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from tools import pins


class PinsTest(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.repo = Path(work.name)
        (self.repo / "catalog").mkdir()
        for name in ("catalog/provenance.json", "lakefile.toml",
                     "lean-toolchain", "lake-manifest.json"):
            shutil.copyfile(pins.ROOT / name, self.repo / name)

    def test_static(self):
        pins.check(self.repo, static=True)

    def test_wrong_or_missing_checkout(self):
        with self.assertRaisesRegex(ValueError, "missing dependency"):
            pins.check(self.repo)
        (self.repo / ".git").mkdir()
        with patch("subprocess.check_output", return_value="a" * 40):
            with self.assertRaisesRegex(ValueError, "unexpected HEAD"):
                pins.checkout(self.repo, "b" * 40)
        with patch("subprocess.check_output", side_effect=["b" * 40, " M source.lean"]):
            with self.assertRaisesRegex(ValueError, "modified tracked"):
                pins.checkout(self.repo, "b" * 40)

    def test_extra_requirement(self):
        with (self.repo / "lakefile.toml").open("a", encoding="utf-8") as f:
            f.write('\n[[require]]\nname = "extra"\n')
        with self.assertRaisesRegex(ValueError, "lakefile.toml"):
            pins.check(self.repo, static=True)

    def test_lock_drift(self):
        path = self.repo / "lake-manifest.json"
        original = path.read_text(encoding="utf-8")
        for package in (pins.HTT, "mathlib", "«lean-formalizations»"):
            with self.subTest(package=package):
                doc = json.loads(original)
                entry = next(r for r in doc["packages"] if r["name"] == package)
                entry["rev"] = "0" * 40
                path.write_text(json.dumps(doc), encoding="utf-8")
                with self.assertRaises(ValueError):
                    pins.check(self.repo, static=True)

    def test_duplicate_package(self):
        path = self.repo / "lake-manifest.json"
        doc = json.loads(path.read_text(encoding="utf-8"))
        doc["packages"].append(doc["packages"][0])
        path.write_text(json.dumps(doc), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "duplicate package"):
            pins.check(self.repo, static=True)
