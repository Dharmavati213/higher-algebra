"""Compare a candidate working tree with a trusted base. This is not approval."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
MODULE = re.compile(r"(HigherAlgebra|HASpec|HABook)/(?:[A-Za-z_][A-Za-z_0-9]*/)*[A-Za-z_][A-Za-z_0-9]*\.lean")
ITEM = re.compile(r"metadata/((?:[0-9]+|[AB])(?:\.[0-9]+)+)\.json")
PROOF = {"implementation", "mode", "proof", "proof_review"}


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


def inspect(root, base, role):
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
    others = git(root, "ls-files", "--others", "--exclude-standard", "-z")
    changes = []
    for path in sorted(set((diff + others).split("\0")) - {""}):
        file = root / path
        source = MODULE.fullmatch(path)
        item = ITEM.fullmatch(path)
        owner = "integration"
        change = {"path": path}
        if file.resolve() != file or file.is_symlink():
            change["reason"] = "link or redirected path"
        elif not file.is_file():
            change["reason"] = "deletion or non-file"
        elif item:
            owner, change["fields"] = item_delta(root, base, path, item[1], path in tracked)
        elif source:
            if source[1] == "HASpec":
                owner = "statement"
            elif not re.match(r"higheralgebra/defs(?:/|\.lean$)", path.casefold()):
                owner = "proof"
        change["scope"] = owner
        change["review"] = {"proof": "implementation and source applicability",
                            "statement": "source statement and affected consumers",
                            "integration": "maintainer review and downstream impact"}[owner]
        changes.append(change)
    violations = [c["path"] for c in changes if role != "integration" and c["scope"] != role]
    return {"base": base, "role": role, "changes": changes, "violations": violations}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True)
    parser.add_argument("--role", choices=["statement", "proof", "integration"], required=True)
    parser.add_argument("--repo", type=Path, default=ROOT)
    args = parser.parse_args()
    try:
        report = inspect(args.repo, args.base, args.role)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        print(json.dumps({"error": str(exc)}))
        return 2
    print(json.dumps(report, indent=2))
    return int(bool(report["violations"]))


if __name__ == "__main__":
    sys.exit(main())
