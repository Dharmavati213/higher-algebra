module

public import HASpec.Ch04.S05.S01.I003
import HigherAlgebra.Operad.FiberProducts
import HigherToposTheory.Chapter5.LimitClosedSectionCategories

open CategoryTheory HigherAlgebra HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HASpec.Ch04S05S01
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HABook

private theorem strictPullback_hom_ext {A B S P : SSet.{u}} {f : A ⟶ S} {g : B ⟶ S}
    {a b : P ⟶ strictPullback f g}
    (h₁ : a ≫ strictPullbackFst f g = b ≫ strictPullbackFst f g)
    (h₂ : a ≫ strictPullbackSnd f g = b ≫ strictPullbackSnd f g) : a = b := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) x

private abbrev fixedFiber {X S : SSet.{u}} (q : X ⟶ S) (v : (Δ[0] : SSet.{u}) ⟶ S) :=
  strictPullback q v

private def fixedFiberMap {X Y S : SSet.{u}} {q : X ⟶ S} {r : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ r = q) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    fixedFiber q v ⟶ fixedFiber r v :=
  strictPullbackLift (strictPullbackFst q v ≫ f) (strictPullbackSnd q v) (by
    rw [Category.assoc, hf]
    ext n x
    exact x.2)

private def fixedFiberComparison {Y S A : SSet.{u}} {r : Y ⟶ S}
    (h : S ⊗ A ⟶ Y) (hh : h ≫ r = fst S A) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    A ⟶ fixedFiber r v :=
  let t := SSet.stdSimplex.isTerminalObj₀.from A
  strictPullbackLift (lift (t ≫ v) (𝟙 A) ≫ h) t (by
    rw [Category.assoc, hh, CartesianMonoidalCategory.lift_fst])

private def fixedFiberChart {X Y S A : SSet.{u}} {q : X ⟶ S}
    (f : X ⟶ Y) (h : S ⊗ A ⟶ Y) (v : (Δ[0] : SSet.{u}) ⟶ S) {r : Y ⟶ S}
    (hf : f ≫ r = q) (hh : h ≫ r = fst S A) :
    fixedFiber (strictPullbackSnd f h ≫ fst S A) v ⟶ fixedFiber q v :=
  strictPullbackLift (strictPullbackFst _ _ ≫ strictPullbackFst f h) (strictPullbackSnd _ _) (by
    have hw : strictPullbackFst f h ≫ q = strictPullbackSnd f h ≫ fst S A := by
      rw [← hf, ← hh, ← Category.assoc, ← Category.assoc]
      congr 1
      ext n x
      exact x.2
    rw [Category.assoc, hw]
    ext n x
    exact x.2)

private theorem fixedFiberProjection_isPullback {X Y S A : SSet.{u}} {q : X ⟶ S}
    {r : Y ⟶ S} (f : X ⟶ Y) (h : S ⊗ A ⟶ Y) (v : (Δ[0] : SSet.{u}) ⟶ S)
    (hf : f ≫ r = q) (hh : h ≫ r = fst S A) :
    IsPullback (fixedFiberChart f h v hf hh)
      (strictPullbackFst _ _ ≫ strictPullbackSnd f h ≫ snd S A)
      (fixedFiberMap f hf v) (fixedFiberComparison h hh v) := by
  let M := fixedFiber (strictPullbackSnd f h ≫ fst S A) v
  let top : M ⟶ fixedFiber q v := fixedFiberChart f h v hf hh
  let left : M ⟶ A := strictPullbackFst _ _ ≫ strictPullbackSnd f h ≫ snd S A
  let right := fixedFiberMap f hf v
  let bottom := fixedFiberComparison h hh v
  have prod_eq (V : SSet.{u}) (a : V ⟶ S ⊗ A) (t : V ⟶ Δ[0])
      (ht : a ≫ fst S A = t ≫ v) :
      a = lift ((a ≫ snd S A ≫ SSet.stdSimplex.isTerminalObj₀.from A) ≫ v) (a ≫ snd S A) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, ht, SSet.stdSimplex.isTerminalObj₀.hom_ext t]
    · rw [CartesianMonoidalCategory.lift_snd]
  have expand (V : SSet.{u}) (a : V ⟶ A) (t : V ⟶ Δ[0]) :
      a ≫ lift (SSet.stdSimplex.isTerminalObj₀.from A ≫ v) (𝟙 A) = lift (t ≫ v) a := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (a ≫ _ ) t,
        CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
        CartesianMonoidalCategory.lift_snd]
  have w : top ≫ right = left ≫ bottom := by
    apply strictPullback_hom_ext
    · let a : M ⟶ S ⊗ A := strictPullbackFst _ _ ≫ strictPullbackSnd f h
      have ht : a ≫ fst S A = strictPullbackSnd _ _ ≫ v := by
        ext n x
        exact x.2
      have hpair : top ≫ right ≫ strictPullbackFst r v = a ≫ h := by
        ext n x
        exact x.1.1.2
      rw [Category.assoc, hpair]
      have ha := congrArg (· ≫ h) (prod_eq M a (strictPullbackSnd _ _) ht)
      rw [ha]
      change lift ((left ≫ SSet.stdSimplex.isTerminalObj₀.from A) ≫ v) left ≫ h =
        left ≫ bottom ≫ strictPullbackFst r v
      rw [← expand M left (left ≫ SSet.stdSimplex.isTerminalObj₀.from A), Category.assoc]
      rfl
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ ?_) (fun c ↦ ?_) (fun c ↦ ?_)
    (fun c m hm₁ hm₂ ↦ ?_)⟩⟩
  · let t := c.fst ≫ strictPullbackSnd q v
    let a := lift (t ≫ v) c.snd
    have hc : (c.fst ≫ strictPullbackFst q v) ≫ f = a ≫ h := by
      have hw := congrArg (· ≫ strictPullbackFst r v) c.condition
      have hw₁ : (c.fst ≫ right) ≫ strictPullbackFst r v =
          (c.fst ≫ strictPullbackFst q v) ≫ f := rfl
      have hw₂ : (c.snd ≫ bottom) ≫ strictPullbackFst r v =
          (c.snd ≫ lift (SSet.stdSimplex.isTerminalObj₀.from A ≫ v) (𝟙 A)) ≫ h := rfl
      rw [hw₁, hw₂, expand _ c.snd t] at hw
      exact hw
    exact strictPullbackLift (strictPullbackLift _ a hc) t (by
      change a ≫ fst S A = t ≫ v
      exact CartesianMonoidalCategory.lift_fst _ _)
  · rfl
  · change lift _ c.snd ≫ snd S A = c.snd
    exact CartesianMonoidalCategory.lift_snd _ _
  · apply strictPullback_hom_ext
    · apply strictPullback_hom_ext
      · exact congrArg (· ≫ strictPullbackFst q v) hm₁
      · apply CartesianMonoidalCategory.hom_ext
        · have hw : (m ≫ strictPullbackFst _ _) ≫ strictPullbackSnd f h ≫ fst S A =
              (m ≫ strictPullbackSnd _ _) ≫ v := by
            ext n x
            exact (m.app n x).2
          rw [Category.assoc (m ≫ _), hw]
          change (m ≫ strictPullbackSnd _ _) ≫ v = lift _ c.snd ≫ fst S A
          rw [CartesianMonoidalCategory.lift_fst]
          exact congrArg (· ≫ v) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        · rw [Category.assoc (m ≫ _)]
          change _ = lift _ c.snd ≫ snd S A
          rw [CartesianMonoidalCategory.lift_snd]
          exact hm₂
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private abbrev commModuleBase : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1))

private noncomputable def commModuleRestriction {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :=
  fixedFiberMap (q := (modTildeOperad p).ι ≫ strictPushforwardProj kCommE0 kCommE1 p)
    (r := (pAlgOperad p).ι ≫ strictPushforwardProj k0CommE0 k0CommE1 p)
    (modTildeToPAlg p) (by ext n x; rfl) commModuleBase

/-- The reviewed forgetful map is the base change of restriction at the vertex ⟨1⟩. -/
private theorem commModulesToCAlg_fibration_of_fixed {C : SSet.{u}}
    (p : C ⟶ FinitePointed.nerve.{u}) (h : categoricalFibrations (commModuleRestriction p)) :
    IsCategoricalFibration (commModulesToCAlg p) := by
  have hw : finStarProdCAlgToPAlg p ≫
      (pAlgOperad p).ι ≫ strictPushforwardProj k0CommE0 k0CommE1 p =
        fst FinitePointed.nerve (commAlgebras p : SSet.{u}) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      ((fst FinitePointed.nerve (commAlgebras p : SSet.{u})).app n x)) = _
    exact Equiv.apply_symm_apply _ _
  have hc : categoricalFibrations (commModulesToCAlg p) :=
    categoricalFibrations.of_isPullback
      (fixedFiberProjection_isPullback (modTildeToPAlg p) (finStarProdCAlgToPAlg p)
        commModuleBase (by ext n x; rfl) hw) h
  intro A B i mi hi
  exact hc i ⟨mi, hi.categoricalEquivalences⟩

end HABook
