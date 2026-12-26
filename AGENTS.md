# Contributor guide

Read the current [Hub goals](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories#current-project-goals)
and [Track 04](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/29)
before work. While paused, keep changes limited to maintainer infrastructure. A citation
or a generated row never grants a work claim.

## After formal resumption

- Follow the Hub claim, lease, worktree and independent review protocol.
  Record the item, owned paths and dependency pins before editing. Reserve
  shared definitions and common lemmas once, with named consumers. Coordinate
  with their owner instead of adding parallel versions.
- Use the same suffix in HASpec and HABook. For example, 1.1.1.9 maps to
  `Ch01/S01/S01/I009.lean`, and A.1.2 to `AppA/S01/I002.lean`.
  Follow [library design and ownership](docs/library.md) for HigherAlgebra.
  Use subject-local `Defs.lean` files only for shared interfaces. Search
  pinned dependencies and outstanding work before introducing new names.
  Trace the consumers of existing modules before changing them.
- Review the source statement independently, including every hypothesis,
  universe and clause. Freeze the reviewed revision and its definition
  dependencies. Proof workers must not change the target. A necessary
  correction gets a separate review and a check of affected consumers.
- Prove a named result against the target. Record exact, specialized,
  equivalent, conditional and corrected formulations distinctly. Verify
  source fidelity separately from Lean correctness. Keep original errata
  visible. Never use a refuted statement as an available theorem.
- No placeholder proofs, custom axioms or warning suppression. Do not edit
  the lock, shared generated files or coverage totals in an item PR.
  For a changed module run `lake build +HABook.Ch01.S01.S01.I009`
  with the appropriate module name. Run `python tools/verify.py --worker --base BASE_SHA`.
  This builds and audits all current leaves without editing the four public roots.
  Do not regenerate or commit roots on a worker branch.
- The integrator runs `python tools/roots.py --write` once on the combined
  tree, runs `python tools/verify.py` without the worker flag,
  commits the generated files and records evidence on that exact revision.
  Independent review and the Hub gates remain necessary. No deployment or
  change to Hub pins follows from a local pass.
- Follow [the review schema](docs/reviews.md) and run the
  [role and path check](docs/changes.md) against the accepted base before root
  generation. Require `python tools/verify.py --require-verified REF` for
  each item proposed as complete. A green metadata workflow is insufficient.
