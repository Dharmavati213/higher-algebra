module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Maps to a standard simplex

A map from a simplicial set to a standard simplex is determined by its values at the vertices.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace SSet.stdSimplex

/-- Two maps to a standard simplex are equal if they agree on vertices. -/
theorem hom_ext_vertices {K : SSet.{u}} {n : ℕ} {f g : K ⟶ Δ[n]}
    (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  refine SSet.hom_ext fun ⟨d⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine stdSimplex.ext _ _ fun i => ?_
  let v := (SimplexCategory.const ⦋0⦌ d i).op
  have h' := h (K.map v x)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h'
  exact congrArg stdSimplex.obj₀Equiv h'

end SSet.stdSimplex
