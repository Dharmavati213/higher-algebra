"""Compare a candidate working tree with a trusted base. This is not approval."""
import argparse
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

if __package__:
    from . import roots
else:
    import roots


ROOT = Path(__file__).resolve().parents[1]
MODULE = re.compile(r"(HigherAlgebra|HASpec|HABook)/(?:[A-Za-z_][A-Za-z_0-9]*/)*[A-Za-z_][A-Za-z_0-9]*\.lean")
ITEM = re.compile(r"metadata/((?:[0-9]+|[AB])(?:\.[0-9]+)+)\.json")
PROOF = {"implementation", "mode", "proof", "proof_review"}
REVIEWS = {
    "triage": "provisional reading and page against the pinned edition",
    "definitions": "shared definitions, assumptions and affected consumers",
    "library": "reusable implementation, assumptions and API ownership",
    "statement": "source statement and affected consumers",
    "proof": "implementation and source applicability",
    "integration": "maintainer review and downstream impact",
}


def file_scope(path):
    if re.fullmatch(r"triage/section-(?:[0-9]+|[A-Z])\.[0-9]+\.csv", path):
        return "triage"
    source = MODULE.fullmatch(path)
    if not source:
        return "integration"
    if source[1] == "HASpec":
        return "statement"
    if source[1] == "HABook":
        return "proof"
    try:
        return roots.library_scope(PurePosixPath(path).with_suffix("").parts[1:])
    except ValueError:
        # Invalid layouts must never qualify for a worker edit.
        return "integration"


def permits(role, scope):
    return role == "integration" or role == scope or (role == "proof" and scope == "library")


def paths(values):
    result = {}
    for path in values:
        p = PurePosixPath(path)
        if (not path or p.is_absolute() or path != p.as_posix() or not p.parts
                or ".." in p.parts or any(c in path for c in "\\:*?[]")):
            raise ValueError(f"expected an exact, repo-relative Git path: {path}")
        if path.casefold() in result:
            raise ValueError(f"duplicate path: {path}")
        result[path.casefold()] = path
    return result


def git(root, *args):
    return subprocess.check_output(
        ["git", "--no-optional-locks", "-C", str(root), *args], stderr=subprocess.PIPE
    ).decode("utf-8")


def unique_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate metadata key")
    return obj


def item_delta(root, base, path, ref, tracked):
    before = (json.loads(git(root, "cat-file", "blob", f"{base}:{path}"),
                         object_pairs_hook=unique_object) if tracked else {})
    after = json.loads((root / path).read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    if not isinstance(before, dict) or not isinstance(after, dict) or after.get("ref") != ref:
        raise ValueError(f"invalid item or mismatched ref in {path}")
    changed = sorted(k for k in before.keys() | after.keys()
                     if k not in before or k not in after or
                     json.dumps(before[k], sort_keys=True) != json.dumps(after[k], sort_keys=True))
    if (tracked and before.get("state") in ("reviewed", "linked", "verified")
            and before.get("review") and after.get("state") in ("linked", "verified")
            and set(changed) <= PROOF | {"state"}):
        return "proof", changed
    if (not PROOF.intersection(before.keys() | after.keys())
            and after.get("state") in ("draft", "reviewed")
            and set(changed) <= {"spec", "review", "state"} | (set() if tracked else {"ref"})):
        return "statement", changed
    return "integration", changed


def inspect(root, base, role, *, owned=(), reserved=()):
    if role not in REVIEWS:
        raise ValueError("unknown role")
    mine, others = paths(owned), paths(reserved)
    if role in ("definitions", "triage") and not mine:
        raise ValueError(f"{role} requires explicit --owned paths")
    conflicts = {mine[key] for key in mine.keys() & others.keys()}
    outside = {p for p in mine.values() if not permits(role, file_scope(p))
               and not (ITEM.fullmatch(p) and role in ("statement", "proof"))}
    root = root.resolve()
    if Path(git(root, "rev-parse", "--show-toplevel").strip()).resolve() != root:
        raise ValueError("expected a repository root")
    if (not re.fullmatch("[0-9a-f]{40}([0-9a-f]{24})?", base)
            or git(root, "rev-parse", "--verify", base + "^{commit}").strip() != base):
        raise ValueError("--base must be the full lowercase SHA of a commit")
    if git(root, "ls-files", "--unmerged"):
        raise ValueError("unresolved merge conflicts")
    tracked = set(git(root, "ls-tree", "-r", "-z", "--name-only", base).split("\0"))
    diff = git(root, "diff", "--no-ext-diff", "--no-renames", "--name-only", "-z", base, "--")
    untracked = git(root, "ls-files", "--others", "--exclude-standard", "-z")
    changes = []
    for path in sorted(set((diff + untracked).split("\0")) - {""}):
        file = root / path
        item = ITEM.fullmatch(path)
        owner = "integration"
        change = {"path": path}
        if file.resolve() != file or file.is_symlink():
            change["reason"] = "link or redirected path"
        elif not file.is_file():
            change["reason"] = "deletion or non-file"
        elif item:
            owner, change["fields"] = item_delta(root, base, path, item[1], path in tracked)
        else:
            owner = file_scope(path)
        change["scope"] = owner
        change["review"] = REVIEWS[owner]
        if mine and mine.get(path.casefold()) != path:
            outside.add(path)
        if path.casefold() in others:
            conflicts.add(path)
        changes.append(change)
    violations = {c["path"] for c in changes if not permits(role, c["scope"])}
    return {"base": base, "role": role, "changes": changes,
            "owned": sorted(mine.values()), "outside_assignment": sorted(outside),
            "conflicts": sorted(conflicts),
            "violations": sorted(violations | outside | conflicts)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True)
    parser.add_argument("--role", choices=sorted(REVIEWS), required=True)
    parser.add_argument("--owned", action="append", default=[], metavar="PATH",
                        help="exact path assigned in the work unit, repeat for each file")
    parser.add_argument("--reserved", action="append", default=[], metavar="PATH",
                        help="exact path reserved by another worker, repeat for each file")
    parser.add_argument("--repo", type=Path, default=ROOT)
    args = parser.parse_args()
    try:
        report = inspect(args.repo, args.base, args.role, owned=args.owned, reserved=args.reserved)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        print(json.dumps({"error": str(exc)}))
        return 2
    print(json.dumps(report, indent=2))
    return int(bool(report["violations"]))


if __name__ == "__main__":
    sys.exit(main())
