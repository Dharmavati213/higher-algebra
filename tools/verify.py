"""Verify a prepared checkout and write local reports under .lake/."""
import argparse
import csv
import json
import subprocess
import sys

import items
import pins

ROOT = items.ROOT


def run(root, *command):
    print(">", *command, flush=True)
    subprocess.run(command, cwd=root, check=True)


def report(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def check_book(root, index, entries, rows):
    """Run Lean on the exact rows just selected from the catalog."""
    out = root / ".lake"
    lean = ("lake", "env", "lean", "-DwarningAsError=true")
    run(root, *lean, "tools/Audit.lean")
    report(out / "ha-correspondence.json", rows)
    run(root, *lean, "tools/Correspondence.lean")
    hashes = items.review_hashes(root, index, entries, rows)
    report(out / "ha-review.json", hashes)
    stale = items.stale_reviews(entries, hashes)
    if stale:
        affected = ", ".join(f"{ref} ({key})" for ref, key in stale)
        raise ValueError(f"stale review evidence: {affected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static", action="store_true",
                        help="check repository structure only, no Lean checks or coverage credit")
    parser.add_argument("--require-verified", action="append", default=[], metavar="REF",
                        help="require this source item to be verified (repeatable)")
    parser.add_argument("--require-all-started", action="store_true",
                        help="require verified correspondence for every registered specification")
    args = parser.parse_args()
    out = ROOT / ".lake"
    if not args.static:
        out.mkdir(exist_ok=True)
        report(out / "ha-status.json", {"passed": False})
    run(ROOT, sys.executable, "tools/roots.py", "--check")
    pins.check(ROOT, static=True)
    index = items.catalog(ROOT)
    entries = items.records(ROOT, index)
    rows = items.correspondence(ROOT, index, entries)
    counts = items.summary(index, entries)
    print("Declared states:", counts, flush=True)
    if args.static:
        if args.require_all_started or args.require_verified:
            parser.error("coverage claims require a full verification")
        print("Static checks only. Lean declarations and review bindings have not been checked.")
        return
    required = set(args.require_verified)
    if args.require_all_started:
        items.require(entries, "no registered specifications to certify")
        required.update(entries)
    missing = sorted(r for r in required if entries.get(r, {}).get("state") != "verified")
    items.require(not missing, f"missing verified correspondence: {', '.join(missing)}")
    run(ROOT, "lake", "--wfail", "--rehash", "build")
    pins.check(ROOT)
    check_book(ROOT, index, entries, rows)

    with (out / "ha-coverage.csv").open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        fields = ["state", "spec", "proof", "implementation", "mode"]
        writer.writerow(["ref", "kind", *fields])
        for ref, item in index.items():
            record = entries.get(ref, {"state": "unstarted"})
            writer.writerow([ref, item["kind"], *(record.get(k, "") for k in fields)])
    report(out / "ha-status.json", {"passed": True, "inventory": len(index),
                                    "states": counts, "required": sorted(required)})
    print(f"Verified links with review records: {counts['verified']}/{len(index)} catalog items.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"Verification failed: {exc}") from exc
