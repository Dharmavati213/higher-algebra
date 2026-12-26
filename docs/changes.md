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
Regenerate roots for testing in a disposable checkout or have the integrator
regenerate them after checking the worker diff.

The diff compares the base with the current working tree, including untracked
files except ignored outputs such as `.lake/`. It checks the net tree, not
individual commits or an intermediate staged snapshot. For integration, run
against a fresh checkout of the proposed head with no local Git overrides.
Do not run untrusted build scripts on the persistent build server.
