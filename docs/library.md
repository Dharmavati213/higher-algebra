# Library design and ownership

Check [Track 04](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/29)
and the live Hub work unit for prerequisites and ownership. These examples
assign no work and promise no results.

## Two ways to find a result

Book readers start with a reference. For example, the catalog maps 1.1.1.9
to `Ch01/S01/S01/I009.lean` under both HASpec and HABook. These paths and
`metadata/1.1.1.9.json` belong to the source item. Its `implementation`
field names a reusable declaration. Several items may name the same one.
The generated HASpec and HABook roots list chapters first, then appendices
A and B in catalog order. This ordering imposes no dependencies between items.

Library users start with a concept. Can someone using a different book
find it and import it with only the assumptions they need? The citation
graph informs the search. Compiled imports give the actual dependencies.

| Need | Placement |
| --- | --- |
| An API provided by a locked dependency | Import the defining upstream module directly. Record any difference in assumptions or universes. |
| A missing definition needed by specifications | A small `HigherAlgebra/<Subject>/Defs.lean` or `HigherAlgebra/<Subject>/<Concept>/Defs.lean` |
| A reusable construction, comparison or theorem | A descriptive module under the subject, for example `HigherAlgebra/Stable/Suspension.lean` |
| A result requiring two independent theories | A separate module importing both. Keep each theory usable on its own. |
| A source-specific specialization or comparison | The numbered HABook file. Move reusable mathematics into the library. |

Choose the weakest sufficient assumptions. Split files when some consumers
would otherwise inherit stronger dependencies or unrelated changes would
repeatedly invalidate reviews. Create directories as needed. Avoid chapter
folders, issue IDs, agent names and catch-all files. A mathematical
namespace may span several modules. Check public names across open PRs.
Discuss common upstream changes with the project that owns the API.

## Stable interfaces

Use the [consumer lookup](#trace-consumers) to find widely imported definitions.
Keep their signatures and meaning stable. Put new properties, comparison
theorems and adapters in separate consuming modules. Private helpers can
stay local. Consider sharing them when there is repeated implementation or
a named second consumer.

Correct a faulty foundation at its source. Coordinate one owner, the reason
for the change, affected statements and a migration order before editing.
Group related changes when that saves repeated builds. Check consumers and
reopen [affected reviews](reviews.md#scope-a-repeat-review) on the candidate.

## A decision from the pinned dependencies

Shared's [IsZero and IsPointed](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/Quasicategories/InitialObjects.lean#L29-L34)
include the existence of a zero vertex. HTT's
[pointedObjects](https://github.com/higher-category-formalization/higher-topos-theory/blob/4d9f02a3e067a81d4ee297dd304b4a8c05ef37fe/HigherToposTheory/Chapter7/PointedObjects.lean#L31-L38)
constructs a subcomplex of arrows with final source. Check types before
identifying concepts that share vocabulary.

Shared's [suspension and loop square results](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/Quasicategories/SuspensionLoopSquares.lean#L84-L101)
use both a chosen zero vertex and
[IsStableQuasicategory](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/Quasicategories/StableQuasicategories.lean#L25-L31).
An application using this stability assumption belongs on the stable side.
Keep facts using only pointedness independent of stability. Reuse the
existing declarations when their types fit. Whether a particular source
item follows still needs independent review.

## Import boundaries

No leaf may import a generated root. Local imports in a `Defs.lean` file
must themselves be definition interfaces. Keep just the data, predicates
and helpers required to state the interface. An ordinary implementation
cannot become a specification dependency through an intermediate file.

The [path check](../tools/roots.py) recognizes `Defs` only as the exact
last component under a subject. It rejects a top-level Defs bucket,
the catalog's numbered paths in the library and inconsistent casing.
The [Lean policy](../HACheck/Imports.lean) uses the declaring module.
HASpec can depend locally on other specifications and these interfaces.
The library cannot depend on either book layer. HABook imports both sides.
A declaration's namespace does not change its module of origin.

## Trace consumers

Run these commands in a verified base checkout before editing. This example
uses the smoke test so it works even with an empty book. Substitute any
existing leaf modules to see their combined impact.

```sh
python tools/verify.py
python tools/impact.py HACheck.Smoke
```

The local report lists direct and transitive consumers and affected source
and proof references. Generated roots are omitted. Changing an implementation
affects proof reviews. Changing an interface may also invalidate source
reviews. Use the result to identify reviewers and order changes. The
[verification digests](reviews.md) determine actual review invalidation.

The lookup uses the compiled graph and correspondence rows in `.lake/`.
It rejects stale local reports. Check outstanding branches, external
consumers and semantic dependencies separately. Run full verification
again on the candidate.

## Work in parallel

1. Search pinned dependencies, local declarations and outstanding PRs.
   Record public names, assumptions, consumers, base SHA, writable paths,
   branch and session on the Hub work unit. Check other sessions under
   the same account. Use separate worktrees and build directories.
2. Coordinate each shared interface once. A definitions worker submits
   a small change for independent review. Library workers can develop
   independent modules in parallel. Identify providers by reviewed SHA.
   When integration slows, offer independent reviews, duplicate checks
   and migration planning to available contributors. Preserve active leases
   and keep unrelated work moving.
3. The statement worker owns the specification and item record until a
   reviewed statement is in the accepted base. The proof worker then owns
   the correspondence and proof fields. An implementation can serve
   several numbered items.
4. Apply [role and path checks](changes.md) to each patch. Resolve competing
   names, shared interfaces and same-item changes before combining. The
   integrator regenerates roots once, verifies the combined tree and checks
   every promised item. Keep cross-worker assignments on the Hub and
   generated reports in the local build directory.
