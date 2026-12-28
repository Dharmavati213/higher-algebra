# Provisional source classifications

Use these [section sheets](../triage/) to decide what to inspect. Check
[Hub #29](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/29)
and the individual work unit for prerequisites and eligibility.
All readings are provisional. They confer no ownership, truth judgment,
review credit, readiness or progress. Keep [citation flags](../catalog/README.md)
and [formal verification](reviews.md) separate.

## Reading a sheet

The first pass covers all 2,866 catalog references. The initial 194 source
readings cover §§1.1, 1.4.1–2, 2.1 and 2.4.1, every flagged item, and all
questions, conjectures and conventions. The remaining 2,672 rows start from
the printed kind alone. These counts describe the initial import.

- `kind` is the original catalog label. A basis of `kind` indicates a
  mechanical suggestion. Remarks, warnings, variants and unfamiliar kinds
  default to `needs-inspection`. Never skip an item because of its kind.
- A basis of `source` records a reading of the [September 2017 PDF](https://www.math.ias.edu/~lurie/papers/HA.pdf)
  with a one-based PDF page and a short reason. The original readings were
  prepared by agents. Check the page against the edition in
  [provenance](../catalog/provenance.json) before relying on them.
- Use `assertion` for a checkable claim, `definition` for a concept,
  `construction` for building an object and `terminology` for names or
  conventions. Distinguish `example` and `expository` from a general claim.
  Use `open-question` and `conjecture` for the source's presentation,
  irrespective of later developments. Record distinct kinds of content as
  `mixed` and identify their separate obligations. Leave uncertain cases
  as `needs-inspection`.

For example, [1.1.1.1](../triage/section-1.1.csv) introduces zero objects
and discusses contractibility. The following remark has a checkable
characterization despite having no citation flag. Read the two claims
independently. [1.4.2.26](../triage/section-1.4.csv) still needs the
flagged upstream comparison. A short reason does not specify all hypotheses.

## Updating a reading

Check `python tools/items.py REF` for the pinned catalog context. Use the
existing work unit to propose a correction with the ref, page, old and new
classes and reason. For an authorized triage edit reserve the exact section
file, update the relevant row's classification, set basis to `source` and
fill in page and reason. Preserve the other readings, order, ref and kind.
Use separate path checks for the triage and implementation roles. A proof
assignment alone does not grant edits to the sheets. Keep a disputed reading
visible with its competing interpretations on the Issue.

```sh
python tools/triage.py
python tools/changes.py --role triage --base FULL_COMMIT_SHA --owned triage/section-1.1.csv
```

Git records the revision history. The structure workflow runs the sheet
test on PRs. For a coordinated catalog update, run `python tools/triage.py --write`
and inspect the diff. This fills kind defaults and keeps source readings.
An edition change, removed reference, duplicate or changed printed kind
on a source reading requires reconciliation before regeneration.

## Reuse in other projects

The [standalone tool](../tools/triage.py) needs Python 3.10+ and a UTF-8
CSV with unique `ref` and `kind` columns. Additional fields such as proof
status are ignored. Use a separate output directory for each project and
edition. The first two numeric components or appendix and section select
the sheet. Other identifiers go to `other.csv`. Use the owning project's
editing policy.

```sh
python tools/triage.py --catalog /path/to/ledger.csv --edition BOOK-EDITION --directory /path/to/notes --write
python tools/triage.py --catalog /path/to/ledger.csv --edition BOOK-EDITION --directory /path/to/notes
```
