module

public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Pullback squares by cancellation

Take two adjacent squares in a quasicategory and suppose that the second one is a pullback square.
A pullback square over the long side then splits, and its first part is again a pullback square.
This gives a pullback of a cospan if one leg of the cospan is a side of a known pullback square.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet (Edge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}}

/-- A map from the interval as an edge between its end points. -/
private def edgeOfHom (f : (Δ[1] : SSet.{u}) ⟶ C) :
    Edge (f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
      (f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) :=
  Edge.mk (SSet.yonedaEquiv f)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const])

/-- Every square has four sides, which are edges between its vertices. -/
theorem exists_isSquareWithSides (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    ∃ (xa : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))
          (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
      (xb : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))
          (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)))
      (ac : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))
          (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))
      (bc : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))
          (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))),
      IsSquareWithSides σ xa xb ac bc :=
  ⟨edgeOfHom (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ σ),
    edgeOfHom (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ σ),
    edgeOfHom (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ σ),
    edgeOfHom (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ σ),
    ⟨Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _,
      Equiv.symm_apply_apply _ _⟩⟩

/-- If two sides of a square are given edges into one vertex, then the square has sides that
extend these two edges. -/
theorem exists_isSquareWithSides_of_cospan {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {a b c : C _⦋0⦌}
    {ac : Edge a c} {bc : Edge b c}
    (hac : SSet.yonedaEquiv.symm ac.edge =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ σ)
    (hbc : SSet.yonedaEquiv.symm bc.edge =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ σ) :
    ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b), IsSquareWithSides σ xa xb ac bc := by
  obtain ⟨xa, xb, ac', bc', h⟩ := exists_isSquareWithSides σ
  have h₁ : ac.edge = ac'.edge := SSet.yonedaEquiv.symm.injective (hac.trans h.bottom.symm)
  have h₂ : bc.edge = bc'.edge := SSet.yonedaEquiv.symm.injective (hbc.trans h.right.symm)
  obtain rfl := (ac'.src_eq.symm.trans (congrArg _ h₁.symm)).trans ac.src_eq
  obtain rfl := (bc'.src_eq.symm.trans (congrArg _ h₂.symm)).trans bc.src_eq
  exact ⟨_, xa, xb, h.left, h.top, hac, hbc⟩

private theorem leftSquare_bottom :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ leftSquareInclusion.{u} =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ rightSquareInclusion := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t
    apply SSet.stdSimplex.ext; intro j; rfl
  · simp [leftSquareInclusion, rightSquareInclusion]

private theorem leftSquare_right :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ leftSquareInclusion.{u} =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftSquareInclusion, SSet.ι₁]

/-- A compatible pair of squares over a triangle, the second of which is a pullback square, extends
to a prism. The squares `O` and `R` have the common side `ze`. In the homotopy category the side
`be` of `O` is the composite of `bc` and the side `ce` of `R`. The new square of the prism is a
pullback square if `O` is one, and `bc` is one of its sides. -/
theorem exists_prism_of_isPullbackSquare [C.Quasicategory]
    {O R : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x b c y z e : C _⦋0⦌}
    {xz : Edge x z} {xb : Edge x b} {ze : Edge z e} {be : Edge b e}
    {yz : Edge y z} {yc : Edge y c} {ce : Edge c e} {bc : Edge b c}
    (hO : IsSquareWithSides O xz xb ze be) (hR : IsSquareWithSides R yz yc ze ce)
    (hR' : IsPullbackSquare R) (h : homMk bc ≫ homMk ce = homMk be) :
    ∃ P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      rightSquareInclusion ≫ P = R ∧ outerSquareInclusion ≫ P = O ∧
      (IsPullbackSquare (leftSquareInclusion ≫ P) ↔ IsPullbackSquare O) ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ leftSquareInclusion ≫ P =
        SSet.yonedaEquiv.symm yc.edge ∧
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ leftSquareInclusion ≫ P =
        SSet.yonedaEquiv.symm bc.edge := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq h
  have hend : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  have hι : (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
  obtain ⟨P, h₁, h₂, h₃, h₄⟩ := exists_pullbackPrism_of_triangle O R
    (SSet.yonedaEquiv.symm t.simplex) hR' (by rw [hend, ← hO.bottom, ← hR.bottom])
    (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, hι, hR.right])
    (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, hι, hO.right])
  refine ⟨P, h₁, h₂, h₄, ?_, ?_⟩
  · rw [← Category.assoc, leftSquare_bottom, Category.assoc, h₁, hR.top]
  · rw [← Category.assoc, leftSquare_right, Category.assoc, h₃,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]

/-- Let `R` be a pullback square with the sides `a ⟶ c ⟶ e` and `a ⟶ z ⟶ e`. A cospan
`a ⟶ c ⟵ b` has a pullback square if the cospan `z ⟶ e ⟵ b` has one, where `b ⟶ e` is the
composite of `b ⟶ c` and `c ⟶ e` in the homotopy category. -/
theorem exists_isPullbackSquare_of_paste [C.Quasicategory]
    {R : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {a b c z e : C _⦋0⦌}
    {az : Edge a z} {ac : Edge a c} {ze : Edge z e} {ce : Edge c e} {bc : Edge b c} {be : Edge b e}
    (hR : IsPullbackSquare R) (hR' : IsSquareWithSides R az ac ze ce)
    (h : homMk bc ≫ homMk ce = homMk be)
    (hO : ∃ (x : C _⦋0⦌) (xz : Edge x z) (xb : Edge x b) (O : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare O ∧ IsSquareWithSides O xz xb ze be) :
    ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare σ ∧ IsSquareWithSides σ xa xb ac bc := by
  obtain ⟨x, xz, xb, O, hO, hO'⟩ := hO
  obtain ⟨P, -, -, h₁, h₂, h₃⟩ := exists_prism_of_isPullbackSquare hO' hR' hR h
  obtain ⟨w, wa, wb, hs⟩ := exists_isSquareWithSides_of_cospan h₂.symm h₃.symm
  exact ⟨w, wa, wb, _, h₁.2 hO, hs⟩

end HigherAlgebra.Limits
