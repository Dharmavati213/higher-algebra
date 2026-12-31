module

public import HigherAlgebra.Limits.SquareSimplices
public import HigherToposTheory.Chapter5.StronglySaturatedClasses

/-!
# The edges of a square

A square `Δ[1] ⊗ Δ[1] ⟶ C` has a top, left, right and bottom edge, with vertices `x`, `y`, `y'` and
`w`, where `y'` is the lower left vertex. We construct squares from two triangles with a common long
edge `x ⟶ w`, and we read off two such triangles from a square.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge squareRightEdge
  squareTopEdge)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing (triangle01 triangle10)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}}

/-- The sides of the triangle through the upper right vertex. -/
private theorem δ_triangle10 (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    stdSimplex.δ 2 ≫ triangle10 ≫ σ = squareTopEdge σ ∧
      stdSimplex.δ 0 ≫ triangle10 ≫ σ = squareRightEdge σ := by
  have h₂ : stdSimplex.δ 2 ≫ triangle10.{u} =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle10, Category.assoc, lift_fst, lift_snd] <;> decide
  have h₀ : stdSimplex.δ 0 ≫ triangle10.{u} =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle10, Category.assoc, lift_fst, lift_snd] <;> decide
  rw [← Category.assoc, h₂, ← Category.assoc, h₀]
  exact ⟨rfl, rfl⟩

/-- The sides of the triangle through the lower left vertex. -/
private theorem δ_triangle01 (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    stdSimplex.δ 2 ≫ triangle01 ≫ σ = squareLeftEdge σ ∧
      stdSimplex.δ 0 ≫ triangle01 ≫ σ = squareBottomEdge σ := by
  have h₂ : stdSimplex.δ 2 ≫ triangle01.{u} =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle01, Category.assoc, lift_fst, lift_snd] <;> decide
  have h₀ : stdSimplex.δ 0 ≫ triangle01.{u} =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle01, Category.assoc, lift_fst, lift_snd] <;> decide
  rw [← Category.assoc, h₂, ← Category.assoc, h₀]
  exact ⟨rfl, rfl⟩

/-- The edges `a`, `b`, `d` and `e` are the top, left, right and bottom edges of the square `σ`. -/
@[expose] def HasEdges {x y y' w : C _⦋0⦌} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (a : Edge x y)
    (b : Edge x y') (d : Edge y w) (e : Edge y' w) : Prop :=
  squareTopEdge σ = SSet.yonedaEquiv.symm a.edge ∧
    squareLeftEdge σ = SSet.yonedaEquiv.symm b.edge ∧
      squareRightEdge σ = SSet.yonedaEquiv.symm d.edge ∧
        squareBottomEdge σ = SSet.yonedaEquiv.symm e.edge

/-- Two triangles with a common long edge are the two halves of a square. -/
theorem exists_square_hasEdges {x y y' w : C _⦋0⦌} {a : Edge x y} {b : Edge x y'} {c : Edge x w}
    {d : Edge y w} {e : Edge y' w} (s : Edge.CompStruct a d c) (t : Edge.CompStruct b e c) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, HasEdges σ a b d e := by
  obtain ⟨σ, ⟨-, hs, ht⟩, -⟩ := existsUnique_square_of_compStruct s t
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · rw [← (δ_triangle10 σ).1, hs, s.δ_two_yonedaEquiv_symm]
  · rw [← (δ_triangle01 σ).1, ht, t.δ_two_yonedaEquiv_symm]
  · rw [← (δ_triangle10 σ).2, hs, s.δ_zero_yonedaEquiv_symm]
  · rw [← (δ_triangle01 σ).2, ht, t.δ_zero_yonedaEquiv_symm]

/-- Every square consists of two triangles with a common long edge. -/
theorem exists_hasEdges (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    ∃ (x y y' w : C _⦋0⦌) (a : Edge x y) (b : Edge x y') (c : Edge x w) (d : Edge y w)
      (e : Edge y' w), HasEdges σ a b d e ∧ Nonempty (Edge.CompStruct a d c) ∧
        Nonempty (Edge.CompStruct b e c) := by
  obtain ⟨a, d, c, b, e, s, t, hs, ht⟩ := exists_compStruct_of_square σ
  refine ⟨_, _, _, _, a, b, c, d, e, ⟨?_, ?_, ?_, ?_⟩, ⟨s⟩, ⟨t⟩⟩
  · rw [← (δ_triangle10 σ).1, hs, s.δ_two_yonedaEquiv_symm]
  · rw [← (δ_triangle01 σ).1, ht, t.δ_two_yonedaEquiv_symm]
  · rw [← (δ_triangle10 σ).2, hs, s.δ_zero_yonedaEquiv_symm]
  · rw [← (δ_triangle01 σ).2, ht, t.δ_zero_yonedaEquiv_symm]

end HigherAlgebra.Limits
