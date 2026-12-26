"""Exercise synthetic items in a disposable, dependency-free Lean package."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "tools"))
import impact
import items
import verify


def exercise(root):
    shutil.copy(REPO / "lean-toolchain", root)
    libraries = ("HigherAlgebra", "HASpec", "HABook", "HACheck")
    for name in (*libraries, "metadata", "tools"):
        (root / name).mkdir()
    for file in ("Audit.lean", "Correspondence.lean", "roots.py"):
        shutil.copy(REPO / "tools" / file, root / "tools")
    shutil.copy(REPO / "HACheck/Imports.lean", root / "HACheck")
    config = 'name = "Fixture"\ndefaultTargets = ["HACheck"]\n'
    for lib in libraries:
        config += f'[[lean_lib]]\nname = "{lib}"\n'
    (root / "lakefile.toml").write_text(config, encoding="utf8")

    def write(path, text):
        (root / path).parent.mkdir(exist_ok=True, parents=True)
        (root / path).write_text(text + "\n", encoding="utf8")

    def run(*cmd, reject=None):
        p = subprocess.run(cmd, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           encoding="utf8", errors="replace")
        if reject:
            if not p.returncode or reject not in p.stdout:
                raise RuntimeError(f"Expected {reject!r}\n{p.stdout}")
            print("Rejected:", reject, flush=True)
        elif p.returncode:
            raise RuntimeError(p.stdout)

    def build():
        run(sys.executable, "tools/roots.py", "--write")
        run("lake", "--wfail", "build")

    def check(item, *, worker=False):
        verify.report(root / "metadata/fixture.json", item)
        entries = items.records(root, index)
        rows = items.correspondence(root, index, entries)
        verify.check_book(root, index, entries, rows, worker=worker)
        return items.load_json(root / ".lake/ha-review.json")["fixture"]

    def evidence(value):
        return {"sha256": value, "url": "https://example.invalid/fixture"}

    suffix = "Ch99.S01.S01.I001"
    index = {"fixture": dict(ref="fixture", kind="lemma", source="synthetic", module_suffix=suffix)}
    defs = "HigherAlgebra/Logic/Identity/Defs.lean"
    write(defs, """def T (P : Prop) := P
theorem helper (P : Prop) (p : T P) : P := p""")
    write("HASpec/Ch99/S01/S01/I001.lean", """import HigherAlgebra.Logic.Identity.Defs
def Statement : Prop := ∀ P : Prop, T P → P""")
    build()
    item = dict(ref="fixture", state="draft", spec="Statement")
    source_hash = check(item)["review"]
    write("HigherAlgebra/Logic/Elimination.lean", """import HigherAlgebra.Logic.Identity.Defs
theorem result (P : Prop) (p : T P) : P := p
theorem other (P : Prop) (p : T P) : P := p
theorem wider (_ : True) (P : Prop) (p : T P) : P := p""")
    book = "HABook/Ch99/S01/S01/I001.lean"
    write(book, """import HASpec.Ch99.S01.S01.I001
import HigherAlgebra.Logic.Elimination
theorem bridge : Statement := result""")
    item.update(state="linked", review=evidence(source_hash), proof="bridge",
                implementation="result", mode="exact")
    proof_hash = check(item, worker=True)["proof_review"]
    run(sys.executable, "tools/roots.py", "--check", reject="regenerate")
    build()
    item.update(state="verified", proof_review=evidence(proof_hash))
    check(item)
    verify.report(root / ".lake/ha-status.json", {"passed": True, "impact_digest": impact.fingerprint(root)})
    plan = impact.lookup(root, ["HigherAlgebra.Logic.Identity.Defs"])
    if plan["spec_refs"] != ["fixture"] or plan["proof_refs"] != ["fixture"]:
        raise RuntimeError("compiled interface consumers missing")
    plan = impact.lookup(root, ["HigherAlgebra.Logic.Elimination"])
    if plan["spec_refs"] or plan["proof_refs"] != ["fixture"]:
        raise RuntimeError("implementation leaked into source review")
    print("Verified synthetic exact correspondence.", flush=True)

    lean = ("lake", "env", "lean")
    corr = (*lean, "tools/Correspondence.lean")
    path = root / ".lake/ha-correspondence.json"
    row = items.load_json(path)[0]
    for changes, message in [
        (dict(implementation="other"), "does not directly reference"),
        (dict(implementation="helper"), "forbidden implementation module"),
        (dict(implementation="wider"), "type mismatch"),
        (dict(book_module="HABook.Other"), "belongs to"),
    ]:
        verify.report(path, [dict(row, **changes)])
        run(*corr, reject=message)
    verify.report(path, [])
    run(*corr, reject="unregistered")

    write(book, """import HASpec.Ch99.S01.S01.I001
import HigherAlgebra.Logic.Elimination
theorem bridge : Statement := wider True.intro""")
    build()
    item.update(state="linked", implementation="wider", mode="derived")
    del item["proof_review"]
    check(item)
    print("Verified synthetic specialization.", flush=True)
    write(defs, "def T (P : Prop) := id P")
    build()
    try:
        check(item)
    except ValueError as exc:
        if "stale review evidence" not in str(exc):
            raise
        print("Rejected:", exc)
    else:
        raise RuntimeError("changed dependency passed review")

    bad = "HigherAlgebra/Other/Defs.lean"
    write(bad, "import HigherAlgebra.Logic.Elimination")
    run(sys.executable, "tools/roots.py", "--check", reject="regenerate")
    build()
    run(*lean, "tools/Audit.lean", reject="forbidden import")
    write(bad, "import HASpec.Ch99.S01.S01.I001")
    build()
    run(*lean, "tools/Audit.lean", reject="forbidden import")
    write(bad, "axiom unapproved : False")
    build()
    run(*lean, "tools/Audit.lean", reject="forbidden axiom")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="ha-test-") as tmp:
        exercise(Path(tmp))
