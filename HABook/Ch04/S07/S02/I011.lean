module

public import HASpec.Ch04.S07.S02.I011
import Mathlib.CategoryTheory.Adjunction.Opposites

open CategoryTheory
open scoped Simplicial

namespace HABook

private def PreservesBot : MorphismProperty SimplexCategory :=
  fun _ _ f => f.toOrderHom 0 = 0

private instance : PreservesBot.IsMultiplicative where
  id_mem _ := rfl
  comp_mem f g hf hg := by
    change g.toOrderHom (f.toOrderHom 0) = 0
    rw [hf, hg]

private abbrev PointedSimplex := WideSubcategory PreservesBot

/-- Extend an ordinal map by sending the new least element to zero. -/
private def extendAtBot {a b : SimplexCategory} (f : a ⟶ b) :
    (⟨⦋a.len + 1⦌⟩ : PointedSimplex) ⟶ (⟨b⟩ : PointedSimplex) :=
  ⟨SimplexCategory.Hom.mk ⟨Fin.cases 0 f.toOrderHom, by
    intro i j hij
    revert hij
    refine Fin.cases (fun _ => Fin.zero_le _) (fun i' => ?_) i
    exact Fin.cases (fun h => absurd h (by simp))
      (fun j' h => f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)) j⟩, by
    unfold PreservesBot
    rfl⟩

private def adjoinBot : SimplexCategory ⥤ PointedSimplex where
  obj a := ⟨⦋a.len + 1⦌⟩
  map f := extendAtBot (SimplexCategory.Hom.mk
    ((Fin.succOrderEmb _).toOrderHom.comp f.toOrderHom))
  map_id a := by
    apply WideSubcategory.hom_ext
    ext i
    exact Fin.cases rfl (fun _ => rfl) i
  map_comp f g := by
    apply WideSubcategory.hom_ext
    ext i
    exact Fin.cases rfl (fun _ => rfl) i

private abbrev forgetBot : PointedSimplex ⥤ SimplexCategory :=
  wideSubcategoryInclusion PreservesBot

/-- A bottom-preserving map out of an extended ordinal is determined on the old ordinal. -/
private def adjoinBotHomEquiv (a : SimplexCategory) (b : PointedSimplex) :
    (adjoinBot.obj a ⟶ b) ≃ (a ⟶ forgetBot.obj b) where
  toFun f := SimplexCategory.Hom.mk
    (f.hom.toOrderHom.comp (Fin.succOrderEmb _).toOrderHom)
  invFun f := extendAtBot f
  left_inv f := by
    apply WideSubcategory.hom_ext
    ext i
    exact Fin.cases (congrArg Fin.val f.property.symm) (fun _ => rfl) i
  right_inv f := by
    ext i
    rfl

private def adjoinBotAdjunction : adjoinBot ⊣ forgetBot :=
  Adjunction.mkOfHomEquiv
    { homEquiv := adjoinBotHomEquiv
      homEquiv_naturality_left_symm := by
        intro a' a b f g
        apply WideSubcategory.hom_ext
        ext i
        exact Fin.cases rfl (fun _ => rfl) i
      homEquiv_naturality_right := by
        intro a b b' f g
        ext i
        rfl }

end HABook
