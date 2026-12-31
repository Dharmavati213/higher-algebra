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
open LeanFormalizations.Quasicategories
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

/-- A map from the interval, as an edge between its end points. -/
theorem exists_edge_symm_eq {x y : C _⦋0⦌} {f : (Δ[1] : SSet.{u}) ⟶ C}
    (h₁ : stdSimplex.δ 1 ≫ f = SSet.const x) (h₀ : stdSimplex.δ 0 ≫ f = SSet.const y) :
    ∃ e : Edge x y, SSet.yonedaEquiv.symm e.edge = f := by
  refine ⟨Edge.mk (SSet.yonedaEquiv f) ?_ ?_, SSet.yonedaEquiv.symm_apply_apply f⟩
  · refine (stdSimplex.yonedaEquiv_δ_comp f 1).symm.trans ?_
    rw [h₁, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  · refine (stdSimplex.yonedaEquiv_δ_comp f 0).symm.trans ?_
    rw [h₀, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

private theorem corner {i j k : Fin 2} {f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (h₁ : stdSimplex.δ i ≫ f ≫ fst _ _ = SSet.const (stdSimplex.obj₀Equiv.symm j))
    (h₂ : stdSimplex.δ i ≫ f ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm k)) :
    stdSimplex.δ i ≫ f =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (SSet.const (stdSimplex.obj₀Equiv.symm k)) :=
  CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, h₁, lift_fst])
    (by rw [Category.assoc, h₂, lift_snd])

/-- If the top and the bottom edge of a square are given, then the left and the right edge are edges
between the four given vertices. -/
theorem exists_hasEdges_of_top_bottom {x y y' w : C _⦋0⦌} {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {a : Edge x y} {e : Edge y' w} (ha : squareTopEdge σ = SSet.yonedaEquiv.symm a.edge)
    (he : squareBottomEdge σ = SSet.yonedaEquiv.symm e.edge) :
    ∃ (b : Edge x y') (d : Edge y w), HasEdges σ a b d e := by
  have h₀₀ : stdSimplex.δ 1 ≫ squareLeftEdge σ = stdSimplex.δ 1 ≫ squareTopEdge σ := by
    rw [squareLeftEdge, squareTopEdge, ← Category.assoc, ← Category.assoc,
      corner (j := 0) (k := 0), corner (j := 0) (k := 0)] <;>
      simp only [lift_fst, lift_snd] <;> decide
  have h₀₁ : stdSimplex.δ 0 ≫ squareLeftEdge σ = stdSimplex.δ 1 ≫ squareBottomEdge σ := by
    rw [squareLeftEdge, squareBottomEdge, ← Category.assoc, ← Category.assoc,
      corner (j := 0) (k := 1), corner (j := 0) (k := 1)] <;>
      simp only [lift_fst, lift_snd] <;> decide
  have h₁₀ : stdSimplex.δ 1 ≫ squareRightEdge σ = stdSimplex.δ 0 ≫ squareTopEdge σ := by
    rw [squareRightEdge, squareTopEdge, ← Category.assoc, ← Category.assoc,
      corner (j := 1) (k := 0), corner (j := 1) (k := 0)] <;>
      simp only [lift_fst, lift_snd] <;> decide
  have h₁₁ : stdSimplex.δ 0 ≫ squareRightEdge σ = stdSimplex.δ 0 ≫ squareBottomEdge σ := by
    rw [squareRightEdge, squareBottomEdge, ← Category.assoc, ← Category.assoc,
      corner (j := 1) (k := 1), corner (j := 1) (k := 1)] <;>
      simp only [lift_fst, lift_snd] <;> decide
  obtain ⟨b, hb⟩ := exists_edge_symm_eq (x := x) (y := y') (f := squareLeftEdge σ)
    (by rw [h₀₀, ha, a.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
    (by rw [h₀₁, he, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
  obtain ⟨d, hd⟩ := exists_edge_symm_eq (x := y) (y := w) (f := squareRightEdge σ)
    (by rw [h₁₀, ha, a.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
    (by rw [h₁₁, he, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
  exact ⟨b, d, ha, hb.symm, hd.symm, he⟩

private theorem δ_one_diagonal : stdSimplex.δ 1 ≫ SimplicialSquareGluing.diagonal.{u} =
    stdSimplex.δ 1 ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [SimplicialSquareGluing.diagonal, Category.assoc, lift_fst, lift_snd]
  decide

private theorem δ_zero_diagonal : stdSimplex.δ 0 ≫ SimplicialSquareGluing.diagonal.{u} =
    stdSimplex.δ 0 ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [SimplicialSquareGluing.diagonal, Category.assoc, lift_fst, lift_snd]
  decide

/-- The two halves of a square with given edges, whose common long edge is the diagonal. -/
theorem HasEdges.exists_diagonal {x y y' w : C _⦋0⦌} {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {a : Edge x y} {b : Edge x y'} {d : Edge y w} {e : Edge y' w} (h : HasEdges σ a b d e) :
    ∃ c : Edge x w, Nonempty (Edge.CompStruct a d c) ∧ Nonempty (Edge.CompStruct b e c) ∧
      SSet.yonedaEquiv.symm c.edge = SimplicialSquareGluing.diagonal ≫ σ := by
  have key {z : C _⦋0⦌} {f : Edge x z} {g : Edge z w} {c : Edge x w} {t : (Δ[2] : SSet.{u}) ⟶ C}
      (h₂ : stdSimplex.δ 2 ≫ t = SSet.yonedaEquiv.symm f.edge)
      (h₀ : stdSimplex.δ 0 ≫ t = SSet.yonedaEquiv.symm g.edge)
      (h₁ : stdSimplex.δ 1 ≫ t = SSet.yonedaEquiv.symm c.edge) :
      Nonempty (Edge.CompStruct f g c) :=
    ⟨Edge.CompStruct.mk (SSet.yonedaEquiv t)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply])⟩
  have h₁ : stdSimplex.δ 1 ≫ SimplicialSquareGluing.diagonal ≫ σ = SSet.const x := by
    rw [← SSet.yonedaEquiv_symm_zero, ← a.δ_one_yonedaEquiv_symm, ← h.1, squareTopEdge,
      ← Category.assoc, ← Category.assoc, δ_one_diagonal]
  have h₀ : stdSimplex.δ 0 ≫ SimplicialSquareGluing.diagonal ≫ σ = SSet.const w := by
    rw [← SSet.yonedaEquiv_symm_zero, ← d.δ_zero_yonedaEquiv_symm, ← h.2.2.1, squareRightEdge,
      ← Category.assoc, ← Category.assoc, δ_zero_diagonal]
  obtain ⟨c, hc⟩ := exists_edge_symm_eq h₁ h₀
  refine ⟨c, key ((δ_triangle10 σ).1.trans h.1) ((δ_triangle10 σ).2.trans h.2.2.1) ?_,
    key ((δ_triangle01 σ).1.trans h.2.1) ((δ_triangle01 σ).2.trans h.2.2.2) ?_, hc⟩
  · rw [hc, ← SimplicialSquareGluing.δ₁_triangle10, Category.assoc]
  · rw [hc, ← SimplicialSquareGluing.δ₁_triangle01, Category.assoc]

end HigherAlgebra.Limits
