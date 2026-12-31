module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Edges with different ends are embedded

An edge `Δ[1] ⟶ S` of a simplicial set whose two ends are different vertices is a monomorphism.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

/-- An edge with different ends is a monomorphism. -/
theorem mono_of_app_ne {S : SSet.{u}} (α : (Δ[1] : SSet.{u}) ⟶ S)
    (h : α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
      α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) : Mono α := by
  have hv : Function.Injective (α.app (op ⦋0⦌)) := by
    intro v w hvw
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hvw h
    · exact absurd hvw.symm h
    · rfl
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [mono_iff_injective]
  intro x y hxy
  refine stdSimplex.ext _ _ fun k ↦ ?_
  have := hv (a₁ := (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op x)
    (a₂ := (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op y) (by
      have h (z) := ConcreteCategory.congr_hom
        (α.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op) z
      exact (h x).trans ((congrArg _ hxy).trans (h y).symm))
  exact congrArg (fun w : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ w 0) this

end HigherAlgebra.SimplicialSet
