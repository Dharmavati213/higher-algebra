"""Fast metadata and review regression tests, no Lean checkout required."""
import json
from pathlib import Path
import tempfile
import unittest

from tools import items, roots


class ItemTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        for path in ("metadata", "HASpec", "HABook", "HigherAlgebra", ".lake"):
            (self.root / path).mkdir()
        self.index = {"a": dict(ref="a", kind="lemma", module_suffix="A", source="fixture")}
        self.spec = self.root / "HASpec/A.lean"
        self.spec.write_bytes(b"-- spec\n")
        self.meta = self.root / "metadata/a.json"
        self.item = dict(ref="a", state="draft", spec="Target")
        self.evidence = dict(url="https://example.invalid/review", sha256="e" * 64)

    def test_inventory(self):
        index = items.catalog(items.ROOT)
        self.assertEqual(index["1.1.4.5"]["review_flags"], "htt_refuted")
        self.assertEqual(items.summary(index, {})["unstarted"], 2866)

    def test_book_imports_follow_the_complete_catalog(self):
        files = [Path(*item["module_suffix"].split(".")).with_suffix(".lean")
                 for item in items.catalog(items.ROOT).values()]
        for layer in ("HASpec", "HABook"):
            self.assertEqual(sorted(files, key=lambda p: roots.module_order(layer, p)), files)

    def test_duplicate_or_unknown_record(self):
        self.meta.write_text('{"ref":"a","ref":"b"}')
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            items.records(self.root, self.index)
        self.meta.rename(self.root / "metadata/b.json")
        with self.assertRaisesRegex(ValueError, "unexpected metadata"):
            items.records(self.root, self.index)

    def test_schema(self):
        for changes in (dict(state="reviewed"), dict(proof="x"), dict(ref="other"),
                        dict(state="verified"), dict(state="reviewed", review={}),
                        dict(state="reviewed", review=dict(self.evidence, url="local"))):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                items.validate(dict(self.item, **changes), "a")

    def test_one_file_per_target(self):
        with self.assertRaisesRegex(ValueError, "unregistered"):
            items.correspondence(self.root, self.index, {})
        item = dict(self.item, state="linked", proof="Bridge", mode="exact",
                    implementation="Impl", review=self.evidence)
        items.validate(item, "a")
        with self.assertRaisesRegex(ValueError, "missing modules"):
            items.correspondence(self.root, self.index, {"a": item})
        (self.root / "HABook/A.lean").touch()
        with self.assertRaisesRegex(ValueError, "unregistered"):
            items.correspondence(self.root, self.index, {"a": self.item})

    def test_transitive_review_scope(self):
        entry = dict(self.item, state="verified", proof="Bridge", mode="derived",
                     implementation="Result", review=self.evidence, proof_review=self.evidence)
        entries = {"a": entry}
        (self.root / "HigherAlgebra/Topic").mkdir()
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                     "HigherAlgebra/Topic/Defs.lean", "HigherAlgebra/Topic/Impl.lean", "HABook/A.lean"):
            (self.root / name).touch()
        graph = {"HASpec.A": ["HigherAlgebra.Topic.Defs"], "HigherAlgebra.Topic.Defs": [],
                 "HigherAlgebra.Topic.Impl": [], "HABook.A": ["HASpec.A", "HigherAlgebra.Topic.Impl"]}
        (self.root / ".lake/ha-imports.json").write_text(json.dumps(list(graph.items())))
        rows = items.correspondence(self.root, self.index, entries)

        def hashes():
            return items.review_hashes(self.root, self.index, entries, rows)

        entry["review"] = dict(self.evidence, sha256=hashes()["a"]["review"])
        entry["proof_review"] = dict(self.evidence, sha256=hashes()["a"]["proof_review"])
        self.spec.write_bytes(b"-- spec\r\n")
        (self.root / "HigherAlgebra/Other").mkdir()
        (self.root / "HigherAlgebra/Other/Defs.lean").write_text("independent")
        self.assertEqual(items.stale_reviews(entries, hashes()), [])
        (self.root / "HigherAlgebra/Topic/Impl.lean").write_text("changed")
        self.assertEqual(items.stale_reviews(entries, hashes()), [("a", "proof_review")])
        for changed in ("HigherAlgebra/Topic/Defs.lean", "HASpec/A.lean", "lake-manifest.json"):
            path = self.root / changed
            original = path.read_bytes()
            path.write_text("different")
            self.assertEqual(items.stale_reviews(entries, hashes()),
                             [("a", "review"), ("a", "proof_review")])
            path.write_bytes(original)
