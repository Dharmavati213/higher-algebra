"""Build or check provisional source classifications for a ref,kind CSV catalog.

Uses only the standard library. No proof state or work assignment is read.
"""
import argparse
import csv
import io
import json
from collections import Counter, defaultdict
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
FIELDS = ["ref", "kind", "classification", "basis", "page", "reason"]
DEFAULTS = {
    **dict.fromkeys(("theorem", "lemma", "proposition", "corollary"), "assertion"),
    "definition": "definition", "construction": "construction",
    "notation": "terminology", "convention": "terminology",
    "example": "example", "question": "open-question", "conjecture": "conjecture",
}
CLASSES = set(DEFAULTS.values()) | {"needs-inspection", "mixed", "expository"}


def sheet(ref):
    # Avoid deriving arbitrary paths from user-supplied identifiers.
    match = re.match(r"^([0-9]+|[A-Z])\.([0-9]+)\.", ref)
    return f"section-{match[1]}.{match[2]}.csv" if match else "other.csv"


def read(path, fields, exact=False):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.DictReader(stream, strict=True)
        header = reader.fieldnames or []
        if (len(header) != len(set(header)) or not set(fields) <= set(header)
                or (exact and header != fields)):
            raise ValueError(f"{path}: expected {fields}")
        for row in reader:
            if None in row or None in row.values() or not all(row[k].strip() for k in ("ref", "kind")):
                raise ValueError(f"{path}:{reader.line_num}: malformed row")
            yield row


def classify(catalog, directory, edition, write=False):
    marker = directory / "edition.txt"
    if not edition or edition != edition.strip() or len(edition.splitlines()) != 1:
        raise ValueError("supply a stable edition identifier")
    if marker.exists():
        if marker.read_text(encoding="utf-8").strip() != edition:
            raise ValueError("source edition changed, reconcile existing readings separately")
    elif not write or any(directory.glob("*.csv")):
        raise ValueError(f"missing {marker}")

    previous = {}
    sheets = {}
    for path in sorted(directory.glob("*.csv")):
        if path.is_symlink():
            raise ValueError(f"unexpected link {path}")
        sheets[path.name] = []
        for row in read(path, FIELDS, exact=True):
            ref = row["ref"]
            if ref in previous or sheet(ref) != path.name:
                raise ValueError(f"{path}: duplicate or misplaced {ref}")
            if row["classification"] not in CLASSES:
                raise ValueError(f"{ref}: invalid classification")
            if row["basis"] == "kind":
                if row["page"] or row["reason"]:
                    raise ValueError(f"{ref}: set basis to source for a reading")
            elif (row["basis"] != "source" or not re.fullmatch("[1-9][0-9]*", row["page"])
                  or not row["reason"].strip()):
                raise ValueError(f"{ref}: a source reading requires a page and rationale")
            previous[ref] = row
            sheets[path.name].append(row)

    proposed = defaultdict(list)
    seen = set()
    counts = Counter()
    for item in read(catalog, ["ref", "kind"]):
        ref, kind = item["ref"], item["kind"]
        if ref in seen:
            raise ValueError(f"duplicate catalog ref {ref}")
        seen.add(ref)
        old = previous.pop(ref, None)
        if old and old["basis"] == "source":
            if old["kind"] != kind:
                raise ValueError(f"{ref}: reconcile changed source kind")
            row = old
        else:
            row = dict(ref=ref, kind=kind, basis="kind", page="", reason="",
                       classification=DEFAULTS.get(kind.lower(), "needs-inspection"))
        proposed[sheet(ref)].append(row)
        counts[row["basis"]] += 1
    if not seen or previous or sheets.keys() - proposed.keys():
        raise ValueError(f"empty catalog, orphan sheet or removed refs {list(previous)[:5]}")
    if not write and proposed != sheets:
        raise ValueError("stale or missing classifications, inspect differences before --write")
    if write:
        directory.mkdir(parents=True, exist_ok=True)
        if not marker.exists():
            marker.write_text(edition + "\n", encoding="utf-8", newline="")
        for name, rows in proposed.items():
            if sheets.get(name) == rows:
                continue
            buf = io.StringIO()
            writer = csv.DictWriter(buf, FIELDS, lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
            (directory / name).write_text(buf.getvalue(), encoding="utf-8", newline="")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path)
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--edition")
    parser.add_argument("--write", action="store_true", help="refresh kind defaults and retain source readings")
    args = parser.parse_args()
    custom = (args.catalog, args.directory, args.edition)
    if any(x is not None for x in custom) and not all(custom):
        parser.error("supply --catalog, --directory and --edition together")
    try:
        if args.catalog:
            counts = classify(*custom, write=args.write)
        else:
            meta = json.loads((ROOT / "catalog/provenance.json").read_text(encoding="utf-8"))
            counts = classify(ROOT / "catalog/items.csv", ROOT / "triage",
                              meta["reported_pdf_sha256"], write=args.write)
    except (OSError, KeyError, ValueError, csv.Error) as exc:
        parser.error(str(exc))
    print(f"Provisional items: {sum(counts.values())}, source: {counts['source']}, kind: {counts['kind']}")


if __name__ == "__main__":
    main()
