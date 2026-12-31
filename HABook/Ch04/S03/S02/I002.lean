module

public import HASpec.Ch04.S03.S02.I002

import LeanFormalizations.Quasicategories.TriangleSectionFamilies

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (mem_fullSubcategory_obj_zero range_le_fullSubcategory_of_vertices)
open HASpec.Bimodules
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)
open scoped Simplicial

universe u

namespace HABook

noncomputable section

private theorem lModBarHomEquiv_precomp {O K L : SSet.{u}} (q : O ⟶ BM.{u})
    (f : L ⟶ RM.{u}) (i : K ⟶ L)
    (g : { g : L ⟶ LModBar q // g ≫ lModBarProj q = f }) :
    (lModBarHomEquiv q (i ≫ f) ⟨i ≫ g.1, by rw [Category.assoc, g.2]⟩).1 =
      (LM.{u} ◁ i) ≫ (lModBarHomEquiv q f g).1 := by
  change (LM.{u} ◁ (i ≫ g.1)) ≫ lModBarEval q =
    (LM.{u} ◁ i) ≫ (LM.{u} ◁ g.1) ≫ lModBarEval q
  rw [whiskerLeft_comp, Category.assoc]

private abbrev atModule (K : SSet.{u}) : K ⟶ RM.{u} :=
  SSet.const (nerveEquiv.symm objRM_m.{u})

private theorem prMap_atModule (K : SSet.{u}) :
    (LM.{u} ◁ atModule K) ≫ prMap = fst LM K ≫ lmIncl := by
  have h : (LM.{u} ◁ atModule K) = fst LM K ≫ lift (𝟙 LM.{u}) (atModule LM.{u}) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.lift_fst, Category.comp_id]
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd]
      rfl
  rw [h, Category.assoc, prMap_slice_RM]

private abbrev BarHomAtModule {O : SSet.{u}} (q : O ⟶ BM.{u}) (K : SSet.{u}) :=
  { g : K ⟶ LModBar q // g ≫ lModBarProj q = atModule K }

/-- At the module color the representing families are precisely the sections over `lmIncl`. -/
private def barSectionEquiv {O : SSet.{u}} (q : O ⟶ BM.{u}) (K : SSet.{u}) :
    BarHomAtModule q K ≃ (K ⟶ FunOver lmIncl q) :=
  (lModBarHomEquiv q (atModule K)).trans
    ((Equiv.subtypeEquivRight (fun _ ↦ by rw [prMap_atModule])).trans
      (sectionSpaceHomEquiv q lmIncl K).symm)

private theorem barSectionEquiv_eval {O K : SSet.{u}} (q : O ⟶ BM.{u})
    (g : BarHomAtModule q K) :
    (sectionSpaceHomEquiv q lmIncl K (barSectionEquiv q K g)).val =
      (lModBarHomEquiv q (atModule K) g).val := by
  simp only [barSectionEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private def barPrecomp {O K L : SSet.{u}} (q : O ⟶ BM.{u})
    (i : K ⟶ L) (g : BarHomAtModule q L) : BarHomAtModule q K :=
  ⟨i ≫ g.1, by rw [Category.assoc, g.2]; rfl⟩

private theorem barSectionEquiv_precomp {O K L : SSet.{u}} (q : O ⟶ BM.{u})
    (i : K ⟶ L) (g : BarHomAtModule q L) :
    barSectionEquiv q K (barPrecomp q i g) = i ≫ barSectionEquiv q L g := by
  apply (sectionSpaceHomEquiv q lmIncl K).injective
  apply Subtype.ext
  rw [barSectionEquiv_eval, sectionSpaceHomEquiv_comp_parameter, barSectionEquiv_eval]
  exact lModBarHomEquiv_precomp q (atModule L) i g

private theorem barSectionEquiv_overMap {O K : SSet.{u}} (q : O ⟶ BM.{u})
    (g : BarHomAtModule q K) (x : K _⦋0⦌) :
    overMap ((barSectionEquiv q K g).app (op ⦋0⦌) x) =
      lift (𝟙 LM.{u}) (stdSimplex.isTerminalObj₀.from LM.{u}) ≫
        LModBarSimplex.map (g.1.app (op ⦋0⦌) x) := by
  have hx := congrArg (fun h : BarHomAtModule q K ↦
    LModBarSimplex.map (h.1.app (op ⦋0⦌) x)) ((lModBarHomEquiv q (atModule K)).left_inv g)
  change (LM.{u} ◁ SSet.yonedaEquiv.symm x) ≫ (lModBarHomEquiv q (atModule K) g).val =
    LModBarSimplex.map (g.1.app (op ⦋0⦌) x) at hx
  unfold overMap
  rw [← SSet.yonedaEquiv_symm_comp, sectionSpaceHomEquiv_comp_parameter, barSectionEquiv_eval, hx]

private theorem barSectionEquiv_mem {O K : SSet.{u}} (q : O ⟶ BM.{u})
    (g : BarHomAtModule q K) (x : K _⦋0⦌) :
    (barSectionEquiv q K g).app (op ⦋0⦌) x ∈ (AlgOver bmMap lmIncl q).obj (op ⦋0⦌) ↔
      g.1.app (op ⦋0⦌) x ∈ (LModTensor q).obj (op ⦋0⦌) := by
  rw [AlgOver, LModTensor, mem_fullSubcategory_obj_zero, mem_fullSubcategory_obj_zero]
  change isOperadMap (lmIncl ≫ bmMap) (q ≫ bmMap)
      (overMap ((barSectionEquiv q K g).app (op ⦋0⦌) x)) ↔ _
  have hover : overMap ((barSectionEquiv q K g).app (op ⦋0⦌) x) ≫ (q ≫ bmMap) =
      lmIncl ≫ bmMap := by
    rw [← Category.assoc, overMap_over]
  have hLM : lmIncl.{u} ≫ bmMap = lmMap := rfl
  rw [isOperadMap, hover, hLM, barSectionEquiv_overMap]
  simp only [eq_self, true_and]
  rfl

end

end HABook
