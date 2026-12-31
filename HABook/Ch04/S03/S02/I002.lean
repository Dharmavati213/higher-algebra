module

public import HASpec.Ch04.S03.S02.I002

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HASpec.Bimodules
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

end

end HABook
