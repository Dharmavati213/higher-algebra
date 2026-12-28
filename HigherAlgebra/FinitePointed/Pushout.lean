module

public import HigherAlgebra.FinitePointed.Square
public import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherAlgebra.FinitePointed.Zero
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The triangle square fails the pushout test

Its top edge is the identity of ⟨0⟩. A pushout would make the bottom leg
invertible, yet the identity and the collapse of ⟨1⟩ agree on that leg.
-/

public section

open CategoryTheory HigherToposTheory SSet

universe u

namespace HigherAlgebra.FinitePointed

/-- The coherent triangle with three zero corners is not a pushout. -/
theorem triangle_not_isPushout : ¬ IsPushoutSquare triangleSquare.{u} := by
  have top : IsEquivalenceEdge (SSet.ι₀ ≫ triangleSquare.{u}) := by
    unfold IsEquivalenceEdge
    apply (isIso_homMk_nerve_iff _).2
    exact zero_isZero_obj.isIso zero_isZero_obj _
  intro hp
  have bottom := (isPushoutSquare_iff_isEquivalenceEdge_ι₁ triangleSquare top).1 hp
  have leg : IsIso triangleLeg.{u} := (isIso_homMk_nerve_iff _).1 bottom
  exact one_id_ne_collapse.{u} ((cancel_epi triangleLeg.{u}).1 rfl)

end HigherAlgebra.FinitePointed
