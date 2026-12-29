module

public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Limits.SquareComparison
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter7.ProductFiniteLimits

/-!
# Products from pullback squares

Let `σ` be a pullback square in a quasicategory whose vertex 11 is final. Then the vertex 00 is a
product of the vertices 10 and 01, also in the homotopy category.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open SSet (stdSimplex)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

/-- The two-point simplicial set is the nerve of a discrete category. -/
private noncomputable def twoDiscreteIso :
    twoDiscrete.{u} ≅ nerve (Discrete (ULift.{u} Bool)) :=
  { hom := coprod.desc (Sigma.ι (fun _ : ULift.{u} Bool ↦ (Δ[0] : SSet.{u})) ⟨false⟩)
      (Sigma.ι (fun _ : ULift.{u} Bool ↦ (Δ[0] : SSet.{u})) ⟨true⟩)
    inv := Sigma.desc fun a ↦ bif a.down then coprod.inr else coprod.inl
    hom_inv_id := by apply coprod.hom_ext <;> simp
    inv_hom_id := by
      apply Sigma.hom_ext
      rintro ⟨b⟩
      cases b <;> simp } ≪≫ (discreteNerveIsoCoproduct (ULift.{u} Bool)).symm

private theorem discreteVertex_twoDiscreteIso_inv (b : Bool) :
    SSet.const (discreteVertex (ULift.up.{u} b)) ≫ twoDiscreteIso.inv =
      bif b then (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete) else coprod.inl := by
  have h : (SSet.const (discreteVertex (ULift.up.{u} b)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      (discreteNerveIsoCoproduct (ULift.{u} Bool)).hom =
        Sigma.ι (fun _ : ULift.{u} Bool ↦ (Δ[0] : SSet.{u})) (ULift.up b) :=
    (Iso.eq_comp_inv _).1 (discreteNerveIsoCoproduct_inv_comp_ι _ _).symm
  rw [twoDiscreteIso, Iso.trans_inv, Iso.symm_inv, reassoc_of% h]
  simp

variable {C : SSet.{u}} [C.Quasicategory]

/-- If a pullback square has a final vertex at 11, then the vertices at 10 and 01 have a product in
the homotopy category. -/
theorem hasLimit_pair_of_isPullbackSquare {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) (h : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    HasLimit (pair (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
      (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)))) := by
  let q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} Bool))) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ twoDiscreteIso.inv) ≫ productSpanOfSquare σ
  have hq : IsProductDiagram q :=
    (isLimitDiagram_restrict_iff_of_op_cofinal
      (isCofinal_of_isCategoricalEquivalence (.of_isIso _)) _).1
        ((isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal σ h).1 hσ)
  let v (b : Bool) := (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex (ULift.up b))
  have hv : HasLimit (pair (SSet.HomotopyCategory.mk (v false))
      (SSet.HomotopyCategory.mk (v true))) := by
    have ex {W : C.HomotopyCategory} (f : ∀ b, W ⟶ SSet.HomotopyCategory.mk (v b)) :=
      hq.exists_comp_leg (w := SSet.HomotopyCategory.objEquiv W) fun a => f a.down
    choose l hl using fun (s : BinaryFan (SSet.HomotopyCategory.mk (v false))
      (SSet.HomotopyCategory.mk (v true))) => ex (Bool.rec s.fst s.snd)
    refine HasLimit.mk ⟨BinaryFan.mk (SSet.HomotopyCategory.homMk (limitConeLeg q _))
      (SSet.HomotopyCategory.homMk (limitConeLeg q _)), BinaryFan.isLimitMk
        l (fun s => hl s ⟨false⟩) (fun s => hl s ⟨true⟩) fun s m h₀ h₁ => hq.hom_ext ?_⟩
    rintro ⟨_ | _⟩
    exacts [h₀.trans (hl s ⟨false⟩).symm, h₁.trans (hl s ⟨true⟩).symm]
  have const_injective {x y : C _⦋0⦌}
      (h : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) = SSet.const y) : x = y := by
    rw [← SSet.yonedaEquiv_const x, h, SSet.yonedaEquiv_const]
  have hd (b : Bool) : (SSet.const (v b) : (Δ[0] : SSet.{u}) ⟶ C) =
      (bif b then (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete) else coprod.inl) ≫
        twoDiscreteToHorn22 ≫
        (LeanFormalizations.Quasicategories.squareConeEquiv C
          (horn22LeftConeIsoSquare.hom ≫ σ)).1 := by
    rw [← discreteVertex_twoDiscreteIso_inv, ← SSet.const_comp, Category.assoc]
    refine congrArg (SSet.const _ ≫ ·) ?_
    have nat {K L : SSet.{u}} (g : K ⟶ L) := simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) g
    dsimp only [q, productSpanOfSquare]
    rw [reassoc_of% nat, reassoc_of% nat]
    rfl
  have h₀ : v false = σ.app (op ⦋0⦌) (squareShapeVertex 1 0) := by
    have h := hd false
    rw [Bool.cond_false, twoDiscreteToHorn22, coprod.inl_desc_assoc, Category.assoc,
      squareRightEdge, stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    exact const_injective h
  have h₁ : v true = σ.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
    have h := hd true
    rw [Bool.cond_true, twoDiscreteToHorn22, coprod.inr_desc_assoc, Category.assoc,
      stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    exact (const_injective h).trans (squareComparison σ).2.2.1
  rwa [h₀, h₁] at hv

end HigherAlgebra.Limits
