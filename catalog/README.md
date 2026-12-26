# Numbered items and citation evidence

The catalog describes the [September 2017 edition of Higher Algebra](https://www.math.ias.edu/~lurie/papers/HA.pdf).
It contains no proof claims, assignments or readiness decisions. An integrator
regenerates the files for a coordinated source or dependency update. Item PRs
leave them untouched.

- [items.csv](items.csv) lists 2,866 numbered items in source order. The key
  is `ref` (a string). The proposed `module_suffix` identifies matching
  HASpec and HABook paths. Many items, such as remarks and notation, may
  never need a theorem. An empty `review_flags` does not establish eligibility.
- [edges.csv](edges.csv) lists 4,169 HA and 791 HTT numbered citation pairs,
  keyed by `(ref, target_book, target_ref)`. The source is the citing HA item.
  Section references and unnumbered passages are excluded. `forward=1`
  points to a later HA item. HTT targets have no forward flag.
- `blocking_candidate=1` means at least one citation context was classified as
  a potential prerequisite. The 2,245 HA and 650 HTT candidates need review.
  Explicit citations can be incidental and implicit prerequisites can be absent.
  The HA candidate graph retains two cycles, 4.5.4.7 ↔ 4.5.4.12 and
  6.2.3.21 ↔ 6.2.3.26. Review each pair together.
- `zip_status` and `snapshot_status` concern only HTT targets, at the
  [original ledger](https://github.com/higher-category-formalization/higher-topos-theory/blob/d785e711c84a8f7cd1aa1673666729a0dd96da7d/docs/ledger.csv)
  and [comparison ledger](https://github.com/higher-category-formalization/higher-topos-theory/blob/4d9f02a3e067a81d4ee297dd304b4a8c05ef37fe/docs/ledger.csv).
  Inspect the hypotheses and notes before using even a proved entry.
- `review_flags` joins observations with ` | `. The flags are `cycle`,
  `htt_refuted` and `htt_planned` for candidate edges, and `source_conflict`
  for a recorded comparison that warrants checking the original texts.

## Provenance

[provenance.json](provenance.json) pins the supplied citation archive, its
reported PDF digest, the comparison ledger, two local joins and the exported
tables. The PDF itself has not been independently re-extracted. All tables
use UTF-8 and LF. Hashes detect drift, not source fidelity or approval.

The maintainer's separate setup workspace holds the local input files and
`export_catalog.py`. Running `python -B export_catalog.py ARCHIVE --check`
there verifies byte-for-byte regeneration. The downstream Lean build does
not need the ZIP. The export omits source summaries, scripts and viewer assets.

## Attribution and license

Lin supplied the Higher Algebra item and citation data used to build this
catalog. The repository's [MIT License](../LICENSE) covers the catalog data
contributed by Lin and the project's original work on these tables. Include
the license notice when redistributing the catalog. The license does not
extend to the cited books, upstream dependencies or other archive contents.
