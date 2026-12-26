# Per-item metadata

Every item in [the source index](../catalog/items.csv) starts in the
`unstarted` state. A worker owns one `<ref>.json` here and the corresponding
module paths. See [the review workflow](../docs/reviews.md) for the schema.
Never store approvals, tokens or private notes in the catalog.
