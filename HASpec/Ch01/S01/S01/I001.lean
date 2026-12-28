module

public import HigherToposTheory.Chapter2.InitialFinalObjects

open HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero IsPointed)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.1.1.1. A zero object is both initial and final,
and pointedness means that such an object exists. -/
@[expose] public def HASpec.zeroAndPointed : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory],
    (∀ z : C _⦋0⦌, IsZero C z ↔ SimplicialMap.IsHInitial z ∧ SimplicialMap.IsHFinal z) ∧
    (IsPointed C ↔ ∃ z : C _⦋0⦌, SimplicialMap.IsHInitial z ∧ SimplicialMap.IsHFinal z)
