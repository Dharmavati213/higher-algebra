module

public import LeanFormalizations.Quasicategories.SimplicialSquareGluing
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Coherent squares as pairs of composition data

A map from `Δ[1] ⊗ Δ[1]` to a simplicial set restricts to the 2-simplex through the vertex 10 and
to the 2-simplex through the vertex 01. Both have the diagonal of the square as their long edge.
Here the two 2-simplices are written as composition data `Edge.CompStruct`, with the vertices of
the square as their vertices. In this form a square is the same as two composition data with a
common composite. No assumption on the simplicial set is needed.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}}

private theorem face_vertex (τ : (Δ[2] : SSet.{u}) ⟶ C) (i : Fin 3) (j : Fin 2) :
    C.δ j (C.δ i (yonedaEquiv τ))
      = τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (i.succAbove (j.succAbove 0))) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
  change τ.app _ _ = _
  congr 1
  fin_cases i <;> fin_cases j <;> decide

private theorem app_vertex (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (T : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) (k : Fin 3) :
    (T ≫ σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)
      = σ.app (op ⦋0⦌) (T.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)) := rfl

/-- Two composition data with a common composite `h` are the two halves of exactly one square. The
vertex 01 of this square is the middle vertex of the second composition. -/
theorem existsUnique_square_of_compStruct {x y z o : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} {a : Edge x o} {b : Edge o z}
    (s : Edge.CompStruct f g h) (t : Edge.CompStruct a b h) :
    ∃! σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) = o ∧
        triangle10 ≫ σ = yonedaEquiv.symm s.simplex ∧
        triangle01 ≫ σ = yonedaEquiv.symm t.simplex := by
  have e : stdSimplex.δ 1 ≫ yonedaEquiv.symm s.simplex
      = stdSimplex.δ 1 ≫ yonedaEquiv.symm t.simplex := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    simp
  refine ⟨glue _ _ e, ⟨?_, triangle10_glue _ _ e, triangle01_glue _ _ e⟩,
    fun τ hτ => glue_unique _ _ e τ hτ.2.1 hτ.2.2⟩
  have h1 := face_vertex (triangle01 ≫ glue _ _ e) 2 0
  rw [app_vertex, triangle01_glue, Equiv.apply_symm_apply, t.d₂, a.tgt_eq] at h1
  exact h1.symm

/-- Every square consists of two composition data with a common composite, whose vertices are the
vertices of the square. -/
theorem exists_compStruct_of_square (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    let vertex (i j : Fin 2) : C _⦋0⦌ :=
      σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)
    ∃ (f : Edge (vertex 0 0) (vertex 1 0)) (g : Edge (vertex 1 0) (vertex 1 1))
      (h : Edge (vertex 0 0) (vertex 1 1))
      (a : Edge (vertex 0 0) (vertex 0 1)) (b : Edge (vertex 0 1) (vertex 1 1))
      (s : Edge.CompStruct f g h) (t : Edge.CompStruct a b h),
      triangle10 ≫ σ = yonedaEquiv.symm s.simplex ∧
      triangle01 ≫ σ = yonedaEquiv.symm t.simplex := by
  have hST : C.δ 1 (yonedaEquiv (triangle10 ≫ σ)) = C.δ 1 (yonedaEquiv (triangle01 ≫ σ)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      δ₁_triangle10_assoc, δ₁_triangle01_assoc]
  refine ⟨.mk (C.δ 2 (yonedaEquiv (triangle10 ≫ σ))) ?_ ?_,
    .mk (C.δ 0 (yonedaEquiv (triangle10 ≫ σ))) ?_ ?_,
    .mk (C.δ 1 (yonedaEquiv (triangle10 ≫ σ))) ?_ ?_,
    .mk (C.δ 2 (yonedaEquiv (triangle01 ≫ σ))) ?_ ?_,
    .mk (C.δ 0 (yonedaEquiv (triangle01 ≫ σ))) ?_ ?_,
    .mk (yonedaEquiv (triangle10 ≫ σ)) rfl rfl rfl,
    .mk (yonedaEquiv (triangle01 ≫ σ)) rfl rfl hST.symm,
    (Equiv.symm_apply_apply _ _).symm, (Equiv.symm_apply_apply _ _).symm⟩
  all_goals
    rw [face_vertex, app_vertex]
    rfl

end HigherAlgebra.Limits
