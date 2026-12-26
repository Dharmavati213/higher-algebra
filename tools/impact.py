"""List direct and transitive local consumers on a verified checkout, before editing."""
import argparse
import json

if __package__:
    from . import items, roots
else:
    import items
    import roots


def fingerprint(root):
    """Bind the local graph and item mapping to their inputs, including new files."""
    paths = [root / name for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                      ".lake/ha-imports.json", ".lake/ha-correspondence.json")]
    paths.extend(root.glob("*.lean"))
    for layer in roots.LAYERS:
        paths.extend((root / layer).rglob("*.lean"))
    for folder in ("catalog", "metadata", "tools"):
        paths.extend(p for p in (root / folder).rglob("*")
                     if p.suffix in (".json", ".csv", ".lean", ".py"))
    return items.digest({p.relative_to(root).as_posix(): items.normalized_hash(p) for p in paths})


def lookup(root, modules):
    out = root / ".lake"
    status = items.load_json(out / "ha-status.json")
    items.require(status["passed"] is True and status.get("impact_digest") == fingerprint(root),
                  "missing or stale verification, rerun tools/verify.py")
    graph = items.unique(items.load_json(out / "ha-imports.json"))
    rows = items.load_json(out / "ha-correspondence.json")
    leaves = {m for layer in roots.LAYERS for m in roots.leaves(root, layer)}
    items.require(graph.keys() - set(roots.LAYERS) == leaves, "incomplete compiled import graph")
    selected = set(modules)
    items.require(selected and selected <= leaves, f"unknown leaf modules: {sorted(selected - leaves)}")

    # Generated aggregate roots are absent from worker checks and never own an API.
    users = {m: set() for m in leaves}
    for name in leaves:
        for dep in graph[name]:
            items.require(dep in users, f"invalid compiled dependency: {name} -> {dep}")
            users[dep].add(name)
    direct = {u for m in selected for u in users[m]} - selected
    affected = selected | direct
    pending = list(direct)
    while pending:
        for name in users[pending.pop()] - affected:
            affected.add(name)
            pending.append(name)

    for field, layer in (("spec_module", "HASpec"), ("book_module", "HABook")):
        expected = {m for m in leaves if m.startswith(layer + ".")}
        items.require({r[field] for r in rows if r[field]} == expected, f"incomplete {layer} mapping")
    return {
        "modules": sorted(selected),
        "direct_consumers": sorted(direct),
        "consumers": sorted(affected - selected),
        "spec_refs": sorted(r["ref"] for r in rows if r["spec_module"] in affected),
        "proof_refs": sorted(r["ref"] for r in rows if r["book_module"] in affected),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+", help="fully qualified local leaf modules")
    try:
        print(json.dumps(lookup(items.ROOT, parser.parse_args().modules), indent=2))
    except (ValueError, TypeError, KeyError, OSError) as exc:
        raise SystemExit(f"Cannot determine impact: {exc}") from exc
