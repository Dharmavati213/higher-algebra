"""Check the HA lock before Lake runs. No network access and no updates."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
HTT = "HigherToposTheory"
URL = "https://github.com/higher-category-formalization/higher-topos-theory.git"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
# Digest of the inherited package records from the approved HTT manifest.
# Update deliberately alongside the catalog, toolchain and lock.
INHERITED = "f94940ea8ec00ff5dd77ea976eb327d9aceddf5c34aa51483a4621c0c9d4eef6"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def packages(root, name):
    doc = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    require(doc["name"] == name and doc["fixedToolchain"] is True
            and doc["packagesDir"] == ".lake/packages" and doc["lakeDir"] == ".lake",
            f"{name}: inconsistent Lake package or layout")
    rows = doc["packages"]
    result = {row["name"]: row for row in rows}
    require(len(result) == len(rows), f"{name}: duplicate package")
    return result


def inherited_digest(rows):
    return hashlib.sha256(json.dumps(sorted(rows, key=lambda r: r["name"]),
                                     sort_keys=True).encode()).hexdigest()


def checkout(path, expected):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-optional-locks", "-C", str(path), *args], encoding="utf-8"
        ).strip()

    require((path / ".git").exists(), f"{path}: missing dependency checkout")
    require(git("rev-parse", "HEAD") == expected, f"{path}: unexpected HEAD")
    require(not git("status", "--porcelain", "--untracked-files=no"),
            f"{path}: modified tracked files")


def check(root, static=False):
    source = json.loads((root / "catalog/provenance.json").read_text(encoding="utf-8"))
    pin = source["htt_commit"]
    require(re.fullmatch(r"[0-9a-f]{40}", pin), "expected a full HTT commit")
    require((root / "lean-toolchain").read_text().strip() == TOOLCHAIN, "unexpected toolchain")
    # Closed subset of TOML, including on Python 3.10 without tomllib.
    lines = (root / "lakefile.toml").read_text(encoding="utf-8").splitlines()
    config = [s.strip() for s in lines if s.strip() and not s.lstrip().startswith("#")]
    expected = ['name = "HigherAlgebra"',
                'defaultTargets = ["HigherAlgebra", "HASpec", "HABook", "HACheck"]',
                'fixedToolchain = true', 'license = "MIT"', 'licenseFiles = ["LICENSE"]',
                '[leanOptions]', 'autoImplicit = false',
                '[[require]]', f'name = "{HTT}"', f'git = "{URL}"', f'rev = "{pin}"']
    for lib in ("HigherAlgebra", "HASpec", "HABook", "HACheck"):
        expected.extend(["[[lean_lib]]", f'name = "{lib}"'])
    require(config == expected, "lakefile.toml differs from approved package configuration")
    lock = packages(root, "HigherAlgebra")
    htt = lock.pop(HTT)
    require(htt == dict(name=HTT, url=URL, type="git", scope="", subDir=None,
                        rev=pin, inputRev=pin, inherited=False,
                        manifestFile="lake-manifest.json", configFile="lakefile.toml"),
            "HTT lock differs from catalog or source URL")
    digest = inherited_digest(lock.values())
    require(digest == INHERITED, f"unexpected inherited package digest {digest}")
    if static:
        return
    deps = root / ".lake/packages"
    book = deps / HTT
    checkout(book, pin)
    require((book / "lean-toolchain").read_text().strip() == TOOLCHAIN,
            "HTT toolchain mismatch")
    ledger = (book / "docs/ledger.csv").read_bytes().replace(b"\r\n", b"\n")
    require(hashlib.sha256(ledger).hexdigest() == source["htt_ledger_sha256"],
            "HTT ledger differs from catalog provenance")
    upstream = packages(book, HTT)
    require(lock == {k: dict(v, inherited=True) for k, v in upstream.items()},
            "HA lock does not inherit the exact HTT dependencies")
    with ThreadPoolExecutor(max_workers=4) as pool:
        jobs = [pool.submit(checkout, deps / k.strip("«»"), row["rev"])
                for k, row in lock.items()]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static", action="store_true", help="skip checks of installed packages")
    args = parser.parse_args()
    try:
        check(ROOT, args.static)
    except (KeyError, TypeError, ValueError, OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"Pin check failed: {exc}") from exc
    print("Dependency lock OK" if args.static else "Dependency lock and tracked checkouts OK")
