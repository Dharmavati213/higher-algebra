module

public import LeanFormalizations.Quasicategories.InitialObjects

@[expose] public section

open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 1.1.1.2. A quasicategory is pointed precisely when
it admits an edge from a final vertex to an initial vertex. -/
def pointedCriterion : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C ↔
    ∃ i t : C _⦋0⦌, IsInitial C i ∧ IsFinal C t ∧
      ∃ e : C _⦋1⦌, C.δ 1 e = t ∧ C.δ 0 e = i

end HASpec
