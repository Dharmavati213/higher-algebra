# Review the scope of a change

Use a trusted copy of the checker and a separate candidate checkout. Choose the
role from the assigned work unit and the full base commit ID from the accepted
integration history. Neither value should be controlled by the candidate.
An initial local draft with no Git history has no comparison base.

```sh
python tools/changes.py --repo /path/to/candidate --base FULL_COMMIT_SHA --role proof
```

The JSON report lists each changed path, the review it needs, the metadata
fields that changed when applicable, and the paths outside the role. Exit 0
means the scope check passed, 1 means a scope violation, and 2 means the
inputs could not be checked. Approval, ownership, actual proofs and the source
review are separate checks.

| Role | Allowed worker changes |
| --- | --- |
| statement | Individual HASpec modules and draft or reviewed item records without proof fields. New records may set their reference. |
| proof | Individual HigherAlgebra modules outside Defs, HABook modules, and proof fields on existing reviewed records. The result must be linked or verified. |
| integration | Reports all changes for review, including generated roots, shared definitions, deletions, policy, locks and tools. Does not sign off on changes. |

Proof fields are `proof`, `implementation`, `mode` and `proof_review`. Either
worker can update `state` within the applicable lifecycle. A proof worker
cannot rewrite the source review or spec even if they know the new digest.
Reopening a statement after a proof has landed requires coordinated integration.

The diff compares the base with the current working tree, including untracked
files except ignored outputs such as `.lake/`. It checks the net tree, not
individual commits or an intermediate staged snapshot. For integration, run
against a fresh checkout of the proposed head with no local Git overrides.
Do not run untrusted build scripts on the persistent build server.

## Parallel integration

1. Work in separate worktrees. Run `python tools/verify.py --worker --base BASE_SHA`
   in each, replacing BASE_SHA with its accepted base. Without the base argument
   only uncommitted changes relative to HEAD are guarded. Worker mode rejects
   changes to the four public roots, the catalog and the lock. It generates
   private audit inputs under `.lake/` from the current module list and uses
   `lake lean` to build their imports. Unpublished modules are checked even if
   absent from the tracked roots. Never stage the audit inputs.
2. CI checks ordinary PRs against the PR base before any generation. The
   static job checks structure only. Only a same-repository integration PR
   under `agent/integrator/`, the merge queue and main use strict root checks.
   Combine approved worker patches on the serial integration branch before
   sending them to main. A worker PR with new leaves is not a release tree.
3. From the combined sources run `python tools/roots.py --write` once.
   Review the export diff and run `python tools/verify.py` with any required
   item checks. Commit the four roots if changed. A bare `roots.py` only
   checks for drift. If a legacy branch contains conflicting generated imports,
   first settle source edits and deletions, then regenerate the roots from
   that combined tree. Never union the import lists or pick one side blindly.
   Catalog, lock and item-record conflicts require separate review.
