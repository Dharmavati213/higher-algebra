# From a source statement to a checked correspondence

These instructions describe the workflow after the maintainer resumes the
track. A review is a decision by an independent reviewer. A digest identifies
what they reviewed. No command here grants approval.

## Inspect a source item

```sh
python tools/items.py
python tools/items.py 1.1.4.5
```

The first command counts **declared** states without checking Lean. The second
also lists the source location, module suffix, citations and review flags.
An HTT row marked refuted needs the original erratum and a comparison of the
corrected assumptions at this particular use. Zero outgoing edges do not
establish readiness.

## Records

One UTF-8 file per active item in `metadata/<ref>.json`. All keys below are
cumulative. Unexpected fields, duplicate keys, unknown IDs and mismatched
file names fail validation. Missing files mean unstarted only if no matching
source or book module exists.

| State | New mandatory data | Check |
| --- | --- | --- |
| unstarted | No file | Listed in the frozen catalog |
| draft | ref, state, spec | A named Prop definition in HASpec |
| reviewed | review | A source review bound to the exact dependency closure |
| linked | proof, implementation, mode | A named HABook theorem using the named implementation |
| verified | proof_review | Independent review evidence for the checked proof and its inputs |

Each review has exactly two fields, `url` (an HTTPS permalink to the
independent review) and `sha256` (64 lowercase hexadecimal characters).
Use a permanent record that identifies the reviewed commit, judgment and
reviewer. The verifier checks link format and content bindings. It does not
authenticate the reviewer, fetch the URL or attest to any mathematical
judgment. See [scope checks](changes.md) for protection against rewriting
a source review in a proof PR.

## One complete review cycle

1. After claiming the work, run `python tools/items.py REF --init HASpec.NAME`
   with a real item ID and declaration name. This creates one draft without
   overwriting an existing file. Put the specification in the indicated
   HASpec module, with all arguments quantified inside the proposition.
2. Run `python tools/verify.py --worker --base BASE_SHA`. Have the reviewer
   check the edition, all clauses, universes, assumptions and chosen definitions.
   After approval set state to reviewed and add the review URL plus that item's
   `review` value from `.lake/ha-review.json`. Re-run verification.
3. In a separate proof change, implement the reusable API, prove the named
   target in the matching HABook module and set state to linked. Record the
   fully qualified names in `proof` and `implementation` and set `mode` to
   `exact` or `derived`. Run the verifier again. See [Lean checks](correspondence.md).
4. After independent implementation and applicability review, add the
   `proof_review` URL and digest from the linked run and set state to verified.
   Run `python tools/verify.py --worker --base BASE_SHA --require-verified REF` for each promised item
   (the flag is repeatable). A claim narrowed to a special case cannot close
   the source statement. Leave it open and keep the conditional lemma in
   HigherAlgebra.
5. Review the candidate diff before regenerating roots on the integration
   branch. The integrator runs `python tools/roots.py --write` once on the
   combined tree, verifies the required IDs without `--worker` and records the tested SHA.

The first format supports a single proposition per item. A conjunction can
cover multiple clauses. For a definition one can state a precise comparison
as a proposition, subject to source review. There is no automatic conversion
of remarks, refutations, conjectures or corrected versions into completed
theorems. Preserve separate evidence of these in the Hub.

## Change detection and scope

The source digest includes the item identity and declaration name, Lean
toolchain, lakefile, lock and transitive local imports of the specification.
The proof digest also includes the source evidence, the mapping and the
transitive imports of the correspondence. The import graph is extracted from
compiled Lean modules. File hashes normalize CRLF. This is deliberately
conservative at module granularity, so comments and unrelated changes within
a shared imported module also invalidate reviews.

Before changing shared code, run the [consumer lookup](library.md#trace-consumers)
on the verified base. When a digest changes, inspect the affected items in
the error report. Reopen
the relevant review at a new revision and reassess its consumers. A script
must not blindly copy fresh hashes into records. An invalid proof or target
can stop verification before new hashes are available.

The normal check validates every present record and refuses unregistered
modules and public targets. It permits drafts. `--require-all-started` rejects
drafts, partial records and an empty set. Neither mode claims that every
numbered item in the book is a theorem. Use `.lake/ha-status.json` only for the
immediately tested tree. Disregard all previous reports after a failed run.
