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
establish readiness. Check [provisional classifications](triage.md)
against the actual text, including mathematical claims inside remarks.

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
2. Pin the draft commit and run `python tools/verify.py --worker --base BASE_SHA`.
   Conduct [blind back-translation](#blind-back-translation) during or after
   the build. After successful verification and independent approval, set
   state to reviewed and add the review URL plus that item's `review` value
   from `.lake/ha-review.json`. Re-run verification.
3. Once the reviewed statement reaches the accepted base, hand off the proof
   fields. In a separate proof change, implement the reusable API, prove the named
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

## Blind back-translation

For a new or materially revised statement use two fresh reviewers independent
of its author. Keep the item in `draft` while the first reading is preliminary.

1. Give reviewer A the proposition, required definitions and Lean context.
   Hide the item number, identifying target name, source text, comments,
   proof, author explanation and previous verdicts. Use a neutral label
   on a reading copy. Keep the checked source unchanged. Ask A to reconstruct
   the objects, universes, quantifiers, assumptions and conclusions in prose.
   Record ambiguities and lock the reading before revealing the source.
2. Reviewer B compares that reading and the actual draft with the cited
   edition, clause by clause. Record missing cases, changed assumptions,
   definition choices and any remaining discrepancy. A disagreement calls
   for investigation, even when the draft compiles.
3. Against the successful build of that revision, B checks Lean's elaborated
   proposition, including resolved names, implicit arguments and instances.
   Reconcile differences with A's reading. If the meaning changed, repeat the
   affected review on the new draft. Keep findings from a failed build
   provisional.

In the existing source review permalink include the revision, A's original
reading, B's comparison, reviewers, build evidence and final decision.
Keep the separate implementation and applicability review in `proof_review`.
Neither record needs new JSON fields.

## Change detection and scope

The source digest includes the item identity and declaration name, Lean
toolchain, lakefile, lock and transitive local imports of the specification.
The proof digest also includes the source evidence, the mapping and the
transitive imports of the correspondence. The import graph is extracted from
compiled Lean modules. File hashes normalize CRLF. This is deliberately
conservative at module granularity, so comments and unrelated changes within
a shared imported module also invalidate reviews.

### Scope a repeat review

Run the [consumer lookup](library.md#trace-consumers) on the verified base
before changing shared code. Inspect the candidate diff and every stale
record. Reopen each affected review. An independent reviewer may request a
fresh assessment even when the digest matches.

- Where the meaning is unchanged, an independent agent may confirm the
  delta for several items together. Link the prior decisions, list each
  reference, old and new revisions and affected consumers, and explain why
  each judgment still applies. A comment-only change may qualify.
- Inspect changed proofs and applications individually when warranted.
  For semantic changes or uncertainty, recheck the affected assumptions,
  definitions and consumers against the source. Escalate unresolved disputes.
- After approval, the authorized owner records the new evidence and digest
  for each reopened review. Refresh source evidence first. It participates
  in the proof digest, so check for newly stale proof reviews before final
  verification. Coordinate through integration for an already linked item.
  Never bulk-copy hashes or let a proof worker rewrite source evidence.
  A failed run cannot certify a revision.

The normal check validates every present record and refuses unregistered
modules and public targets. It permits drafts. `--require-all-started` rejects
drafts, partial records and an empty set. Neither mode claims that every
numbered item in the book is a theorem. Use `.lake/ha-status.json` only for the
immediately tested tree. Disregard all previous reports after a failed run.
