# Compiled correspondence checks

Use the repository verification command. It generates a local JSON array at
`.lake/ha-correspondence.json` for [the Lean checker](../tools/Correspondence.lean).
An empty array is valid only when there are no public targets or book theorems.
The checker looks up the declaring module in Lean's environment independently
of the declaration's namespace.

| Mode | Required evidence |
| --- | --- |
| `spec` | A named definition of type `Prop` in the specified HASpec module. The three proof-related fields must be empty strings. |
| `exact` | The named target, a book theorem and an implementation theorem whose fully quantified type is definitionally equal to the target. |
| `derived` | The named target and a book theorem that uses the implementation theorem. The implementation may be more general. |

Put all quantified variables inside the proposition. State the book theorem
with the target's name as its entire type. A copy of the proposition's body
does not preserve this link. Match universe binders in order. The checker
compares generic universe parameters, regardless of their names.

Each public HASpec definition of type `Prop` and each public HABook theorem
needs one record. Private and internal names do not count. Keep helper
theorems private or place reusable results in HigherAlgebra. Multiple items
can reference the same implementation. The implementation must come from
outside the source, correspondence and test layers. Subject-local
`Defs.lean` files may contain helpers needed to construct a definition.
The correspondence checker rejects these files as implementation providers.

Both proof modes require a direct occurrence of the implementation theorem
in the elaborated book proof. An indirect reference through a helper can
fail this check. A syntactic reference alone cannot establish mathematical
necessity. Reviewers still need to check the source translation, assumptions,
specialization and treatment of errata. Run the separate axiom audit too.
