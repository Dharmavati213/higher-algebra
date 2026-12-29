module

public import HASpec.Ch02.S01.S04.I005
import HigherAlgebra.MarkedSimplicialSet.NaturalMarking
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

public section

open CategoryTheory HigherAlgebra SSet
open HigherToposTheory (nerveEdge)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Notation 2.1.4.5. The natural marking consists of the inert
edges, and a map of operads is exactly a map of the naturally marked preoperads. -/
theorem operadNaturalMarking : HASpec.operadNaturalMarking.{u} := by
  unfold HASpec.operadNaturalMarking
  intro inert _ _ inertEdge _ _ _ natural X _ p _
  let T : Set ((Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :=
    {e | ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ inert f}
  have marked (A : SSet.{u}) [A.Quasicategory] (r : A ⟶ FinitePointed.nerve.{u}) :
      (natural A r).obj.left.marked = {e | inertEdge r e} := by
    have : InnerFibration (natural A r).obj.hom.hom :=
      (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).mpr inferInstance
    exact MarkedOver.marked_eq_cocartesian (T := T) (natural A r) rfl
  refine ⟨marked X p, ?_⟩
  intro Y _ q _ F
  have h := MarkedOver.map_iff_exists_hom (T := T) (natural X p) (natural Y q) F
  rw [marked X p, marked Y q] at h
  exact h

end HABook
