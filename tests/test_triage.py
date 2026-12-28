import csv
import tempfile
import unittest
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import triage


class TriageTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.catalog = self.root / "ledger.csv"
        self.notes = self.root / "notes"
        self.sheet = self.notes / "section-1.1.csv"
        self.rows = "ref,kind,status\n1.1.1.2,Remark,refuted\nA.2.1,Theorem,planned\n"
        self.catalog.write_text(self.rows, encoding="utf-8")
        self.check(write=True)

    def check(self, write=False, edition="edition-1"):
        return triage.classify(self.catalog, self.notes, edition, write)

    def amend(self, label="assertion", page="17", reason="Characterizes pointedness"):
        with self.sheet.open("w", encoding="utf-8", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(triage.FIELDS)
            writer.writerow(["1.1.1.2", "Remark", label, "source", page, reason])

    def test_catalog_and_evidence_are_separate(self):
        self.assertEqual(self.check(), {"kind": 2})
        self.assertIn("needs-inspection", self.sheet.read_text(encoding="utf-8"))
        self.amend(reason="A statement, with a comma")
        self.catalog.write_text(self.rows + "1.1.1.3,NewKind,proved\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "stale"):
            self.check()
        self.check(write=True)
        self.assertEqual(self.check(), {"source": 1, "kind": 2})
        self.assertIn("A statement, with a comma", self.sheet.read_text(encoding="utf-8"))
        self.assertNotIn("proved", self.sheet.read_text(encoding="utf-8"))

    def test_wrong_edition_changed_kind_or_removed_item(self):
        self.amend()
        original = self.sheet.read_bytes()
        with self.assertRaisesRegex(ValueError, "edition"):
            self.check(write=True, edition=" edition-1 ")
        with self.assertRaisesRegex(ValueError, "edition"):
            self.check(write=True, edition="edition-2")
        for data in (self.rows.replace("Remark", "Lemma"), self.rows.replace("1.1.1.2", "1.1.1.3"),
                     self.rows + "1.1.1.2,Remark,planned\n"):
            self.catalog.write_text(data, encoding="utf-8")
            with self.assertRaises(ValueError):
                self.check(write=True)
            self.assertEqual(original, self.sheet.read_bytes())

    def test_invalid_reading(self):
        for kw in ({"reason": " "}, {"label": "verified"}, {"page": "0"}):
            self.amend(**kw)
            with self.assertRaises(ValueError):
                self.check()

    def test_repo_snapshot(self):
        import json
        base = triage.ROOT
        edition = json.loads((base / "catalog/provenance.json").read_text(encoding="utf-8"))
        counts = triage.classify(base / "catalog/items.csv", base / "triage",
                                 edition["reported_pdf_sha256"])
        self.assertEqual(sum(counts.values()), 2866)
