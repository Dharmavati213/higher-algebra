"""Source inventory, per-item records and review bindings (Python 3.10+)."""
import argparse
import csv
import hashlib
import json
import re
from collections import Counter
from pathlib import Path
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
STATES = ("unstarted", "draft", "reviewed", "linked", "verified")
FIELDS = {
    "draft": {"ref", "state", "spec"},
    "reviewed": {"review"},
    "linked": {"proof", "implementation", "mode"},
    "verified": {"proof_review"},
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, f"duplicate key {key}")
        obj[key] = value
    return obj


def load_json(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def normalized_hash(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def catalog(root):
    folder = root / "catalog"
    provenance = load_json(folder / "provenance.json")
    for name in ("items.csv", "edges.csv"):
        require(normalized_hash(folder / name) == provenance["sha256"][name],
                f"catalog digest mismatch: {name}")
    with (folder / "items.csv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    index = unique((row["ref"], row) for row in rows)
    require(len(index) == 2866, "unexpected HA inventory size")
    require(len({r["module_suffix"].lower() for r in rows}) == len(rows),
            "overlapping module paths")
    return index


def validate(record, ref):
    require(isinstance(record, dict) and record.get("ref") == ref, f"{ref}: mismatched ref")
    state = record.get("state")
    require(isinstance(state, str) and state in FIELDS, f"{ref}: invalid state {state!r}")
    keys = set().union(*(FIELDS[k] for k in STATES[1:STATES.index(state)+1]))
    require(keys == record.keys(), f"{ref}: missing or unexpected fields {sorted(keys ^ record.keys())}")
    for key in ("spec", "proof", "implementation"):
        if key in record:
            name = record[key]
            require(isinstance(name, str) and all(name.split(".")) and not re.search(r"[\s«»]", name),
                    f"{ref}: expected a simple declaration name in {key}")
    if "mode" in record:
        require(record["mode"] in ("exact", "derived"), f"{ref}: invalid correspondence mode")
    for key in ("review", "proof_review"):
        if key not in record:
            continue
        value = record[key]
        require(isinstance(value, dict) and set(value) == {"sha256", "url"},
                f"{ref}: {key} needs sha256 and url")
        require(isinstance(value["sha256"], str) and re.fullmatch("[a-f0-9]{64}", value["sha256"]),
                f"{ref}: invalid review digest")
        require(isinstance(value["url"], str), f"{ref}: expected a review link")
        url = urlsplit(value["url"])
        require(url.scheme == "https" and url.hostname and not url.username and url.path.strip("/"),
                f"{ref}: expected an HTTPS link to independent review evidence")


def records(root, index):
    result = {}
    folder = root / "metadata"
    for file in sorted(folder.rglob("*")):
        if file.is_dir() or file == folder / "README.md":
            continue
        ref = file.stem
        require(file.parent == folder and file.suffix == ".json" and ref in index,
                f"unexpected metadata path {file}")
        record = load_json(file)
        validate(record, ref)
        result[ref] = record
    return result


def correspondence(root, index, entries):
    rows = []
    expected = {"HASpec": set(), "HABook": set()}
    for ref, item in entries.items():
        suffix = index[ref]["module_suffix"]
        spec = "HASpec." + suffix
        proof = "HABook." + suffix if "proof" in item else ""
        expected["HASpec"].add(spec)
        if proof:
            expected["HABook"].add(proof)
        rows.append(dict(ref=ref, spec_module=spec, book_module=proof, spec=item["spec"],
                         proof=item.get("proof", ""), implementation=item.get("implementation", ""),
                         mode=item.get("mode", "spec")))
    for layer, names in expected.items():
        actual = {".".join(p.relative_to(root).with_suffix("").parts)
                  for p in (root / layer).rglob("*.lean")}
        require(names == actual, f"{layer}: missing modules {sorted(names-actual)}, "
                f"unregistered modules {sorted(actual-names)}")
    return rows


def digest(value):
    payload = json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(payload.encode()).hexdigest()


def review_hashes(root, index, entries, rows):
    """Use Lean's compiled graph, never a regex over import lines."""
    graph = unique(load_json(root / ".lake/ha-imports.json"))
    pins = {p: normalized_hash(root / p) for p in
            ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
    memo = {}

    def closure(module):
        if module not in memo:
            require(module in graph, f"missing compiled module {module}")
            path = root.joinpath(*module.split(".")).with_suffix(".lean")
            files = {dep: closure(dep) for dep in graph[module]}
            memo[module] = digest([module, normalized_hash(path), files])
        return memo[module]

    hashes = {}
    for row in rows:
        ref = row["ref"]
        identity = [index[ref][k] for k in ("ref", "kind", "source")]
        source = digest([pins, identity, row["spec"], closure(row["spec_module"])])
        hashes[ref] = {"review": source}
        if row["book_module"]:
            data = [source, entries[ref]["review"], row, closure(row["book_module"])]
            hashes[ref]["proof_review"] = digest(data)
    return hashes


def stale_reviews(entries, hashes):
    return [(ref, key) for ref, values in hashes.items() for key, digest in values.items()
            if key in entries[ref] and entries[ref][key]["sha256"] != digest]


def summary(index, entries):
    counts = Counter(r["state"] for r in entries.values())
    counts["unstarted"] = len(index) - len(entries)
    return {key: counts[key] for key in STATES}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", nargs="?")
    parser.add_argument("--init", metavar="SPEC", help="create a draft record, never overwrite")
    args = parser.parse_args()
    index = catalog(ROOT)
    entries = records(ROOT, index)
    if not args.ref and not args.init:
        print(json.dumps(summary(index, entries), indent=2))
        return
    if args.ref not in index:
        parser.error("unknown HA item")
    ref = args.ref
    if args.init:
        draft = dict(ref=ref, state="draft", spec=args.init)
        validate(draft, ref)
        path = ROOT / "metadata" / f"{ref}.json"
        with path.open("x", encoding="utf-8", newline="\n") as f:
            json.dump(draft, f, ensure_ascii=False, indent=2)
            f.write("\n")
        entries[ref] = draft
    with (ROOT / "catalog/edges.csv").open(encoding="utf-8", newline="") as f:
        edges = [e for e in csv.DictReader(f) if e["ref"] == ref]
    print(json.dumps(dict(item=index[ref], record=entries.get(ref, {"state": "unstarted"}),
                          citations=edges), indent=2, ensure_ascii=False))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError) as exc:
        raise SystemExit(str(exc)) from exc
