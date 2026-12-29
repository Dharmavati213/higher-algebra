module

public import HASpec.Ch02.S01.S04.I002
import HigherAlgebra.MarkedSimplicialSet.SimplexMarking

public section

open CategoryTheory HigherAlgebra
open HigherToposTheory (nerveEdge)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Definition 2.1.4.2, compared with the library category of marked simplicial
sets over a base. -/
theorem infinityPreoperads : HASpec.infinityPreoperads.{u} := by
  unfold HASpec.infinityPreoperads
  intro inert _ _ _ _ _
  let T : Set (FinitePointed.nerve.{u} _⦋1⦌) :=
    {s | ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), s = ComposableArrows.mk₁ f ∧ inert f}
  let E : Set ((Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :=
    {e | ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ inert f}
  have h (s : FinitePointed.nerve.{u} _⦋1⦌) : SSet.yonedaEquiv.symm s ∈ E ↔ s ∈ T :=
    exists₃_congr fun _ _ _ ↦ and_congr_left' SSet.yonedaEquiv.symm.injective.eq_iff
  exact ⟨SimplexMarkedOver.toMarkedOver_isEquivalence T E h,
    SimplexMarkedOver.toMarkedOver_obj_bijective T E h⟩

end HABook
