# Reusable mathematics

Organize modules by mathematical subject, then by the assumptions and
constructions each result needs. Keep book references in HASpec, HABook and
item records. One library result can serve many numbered items.

Use `HigherAlgebra/<Subject>/…/Defs.lean` for a small interface that source
statements need. Place results beside it in descriptive modules. A subject
that only extends an upstream API may need no local definitions at all.

Read [library design and ownership](../docs/library.md) before proposing a
new API. Coordinate shared providers and their consumers through
[Hub #29](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/29)
and the relevant work units.
