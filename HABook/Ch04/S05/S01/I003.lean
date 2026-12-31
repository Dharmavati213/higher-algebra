module

public import HASpec.Ch04.S05.S01.I003
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Quasicategory.MapsOver
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter7.ProductWedgeComparison
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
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

open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)

private abbrev fixedShape {K S : SSet.{u}} (e : K ⟶ S) (v : (Δ[0] : SSet.{u}) ⟶ S) :=
  strictPullback v e

private theorem fixedSimplex_base {K S T C : SSet.{u}} {e₀ : K ⟶ S} {e₁ : K ⟶ T}
    {p : C ⟶ T} {v : (Δ[0] : SSet.{u}) ⟶ S} {n : SimplexCategoryᵒᵖ}
    (s : (fixedFiber (strictPushforwardProj e₀ e₁ p) v).obj n) :
    s.1.1.base = SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫ v := by
  have h := congrArg SSet.yonedaEquiv.symm s.2
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv s.1.1.base) =
    SSet.yonedaEquiv.symm (v.app n s.1.2) at h
  rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm s.1.2)] at h
  exact h

private def fixedFamilyJoin {K S L : SSet.{u}} {e : K ⟶ S} {v : (Δ[0] : SSet.{u}) ⟶ S}
    {b : L ⟶ S} (hb : b = SSet.stdSimplex.isTerminalObj₀.from L ≫ v) :
    fixedShape e v ⊗ L ⟶ strictPullback b e :=
  strictPullbackLift (snd _ _) (fst _ _ ≫ strictPullbackSnd _ _) (by
    rw [hb, ← Category.assoc]
    have ht : snd (fixedShape e v) L ≫ SSet.stdSimplex.isTerminalObj₀.from L =
        fst (fixedShape e v) L ≫ strictPullbackFst v e :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [ht, Category.assoc, Category.assoc]
    congr 1
    ext n x
    exact x.2)

private def fixedFamilySplit {K S L : SSet.{u}} {e : K ⟶ S} {v : (Δ[0] : SSet.{u}) ⟶ S}
    {b : L ⟶ S} (hb : b = SSet.stdSimplex.isTerminalObj₀.from L ≫ v) :
    strictPullback b e ⟶ fixedShape e v ⊗ L :=
  lift (strictPullbackLift (strictPullbackFst b e ≫ SSet.stdSimplex.isTerminalObj₀.from L)
    (strictPullbackSnd b e) (by
      rw [Category.assoc, ← hb]
      ext n x
      exact x.2)) (strictPullbackFst b e)

private def fixedFamilyIso {K S L : SSet.{u}} {e : K ⟶ S} {v : (Δ[0] : SSet.{u}) ⟶ S}
    {b : L ⟶ S} (hb : b = SSet.stdSimplex.isTerminalObj₀.from L ≫ v) :
    fixedShape e v ⊗ L ≅ strictPullback b e where
  hom := fixedFamilyJoin hb
  inv := fixedFamilySplit hb
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, fixedFamilySplit, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      apply strictPullback_hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rfl
    · rw [Category.assoc, fixedFamilySplit, CartesianMonoidalCategory.lift_snd, Category.id_comp]
      rfl
  inv_hom_id := by
    apply strictPullback_hom_ext
    · change fixedFamilySplit hb ≫ snd _ _ = strictPullbackFst b e
      exact CartesianMonoidalCategory.lift_snd _ _
    · change fixedFamilySplit hb ≫ fst _ _ ≫ strictPullbackSnd v e = strictPullbackSnd b e
      rw [← Category.assoc, fixedFamilySplit, CartesianMonoidalCategory.lift_fst]
      rfl

private noncomputable def fixedSectionApp {K S T C : SSet.{u}} {e₀ : K ⟶ S} {e₁ : K ⟶ T}
    {p : C ⟶ T} {v : (Δ[0] : SSet.{u}) ⟶ S} {n : SimplexCategoryᵒᵖ}
    (s : (fixedFiber (strictPushforwardProj e₀ e₁ p) v).obj n) :
    (sectionSpace p (strictPullbackSnd v e₀ ≫ e₁)).obj n :=
  SSet.yonedaEquiv ((sectionSpaceHomEquiv p (strictPullbackSnd v e₀ ≫ e₁)
      (stdSimplex.obj n.unop)).symm ⟨fixedFamilyJoin (fixedSimplex_base s) ≫ s.1.1.fiber, by
    rw [Category.assoc, s.1.1.comm, ← Category.assoc (fixedFamilyJoin _),
      ← Category.assoc (fst _ _)]
    rfl⟩)

private theorem yoneda_reindex {X : SSet.{u}} {m n : SimplexCategoryᵒᵖ}
    (φ : m ⟶ n) (s : X.obj m) :
    SSet.yonedaEquiv.symm (X.map φ s) =
      stdSimplex.map φ.unop ≫ SSet.yonedaEquiv.symm s := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  rfl

private noncomputable def fixedSectionMap {K S T C : SSet.{u}} (e₀ : K ⟶ S) (e₁ : K ⟶ T)
    (p : C ⟶ T) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    fixedFiber (strictPushforwardProj e₀ e₁ p) v ⟶
      sectionSpace p (strictPullbackSnd v e₀ ≫ e₁) where
  app _ := TypeCat.ofHom fixedSectionApp
  naturality m n φ := by
    apply ConcreteCategory.hom_ext
    intro s
    apply SSet.yonedaEquiv.symm.injective
    apply sectionSpace_hom_ext
    change (sectionSpaceHomEquiv p _ (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm (fixedSectionApp
        ((fixedFiber (strictPushforwardProj e₀ e₁ p) v).map φ s)))).val =
      (sectionSpaceHomEquiv p _ (stdSimplex.obj n.unop)
        (SSet.yonedaEquiv.symm ((sectionSpace p _).map φ (fixedSectionApp s)))).val
    rw [yoneda_reindex, sectionSpaceHomEquiv_comp_parameter]
    simp only [fixedSectionApp, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    let t := (fixedFiber (strictPushforwardProj e₀ e₁ p) v).map φ s
    change fixedFamilyJoin (fixedSimplex_base t) ≫
      strictPullbackMapLeft (stdSimplex.map φ.unop) s.1.1.base e₀ ≫ s.1.1.fiber =
        (fixedShape e₀ v ◁ stdSimplex.map φ.unop) ≫
          fixedFamilyJoin (fixedSimplex_base s) ≫ s.1.1.fiber
    simp only [← Category.assoc]
    refine congrArg (· ≫ s.1.1.fiber) ?_
    apply strictPullback_hom_ext <;> rfl

private theorem fixedSectionMap_isIso {K S T C : SSet.{u}} (e₀ : K ⟶ S) (e₁ : K ⟶ T)
    (p : C ⟶ T) (v : (Δ[0] : SSet.{u}) ⟶ S) : IsIso (fixedSectionMap e₀ e₁ p v) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  let L := stdSimplex.obj n.unop
  let q := strictPullbackSnd v e₀ ≫ e₁
  let E := sectionSpaceHomEquiv p q L
  have value (s : (fixedFiber (strictPushforwardProj e₀ e₁ p) v).obj n) :
      (E (SSet.yonedaEquiv.symm (fixedSectionApp s))).val =
        fixedFamilyJoin (fixedSimplex_base s) ≫ s.1.1.fiber := by
    simp only [E, q, L, fixedSectionApp, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  refine (CategoryTheory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro s t he
    change fixedSectionApp s = fixedSectionApp t at he
    have hb := (fixedSimplex_base s).trans (fixedSimplex_base t).symm
    have hz : s.1.1 = t.1.1 := by
      apply PushforwardSimplex.ext hb
      cases s with
      | mk s hs =>
        cases t with
        | mk t ht =>
          rcases s with ⟨⟨bs, fs, ws⟩, ds⟩
          rcases t with ⟨⟨bt, ft, wt⟩, dt⟩
          dsimp only at hb
          subst bt
          have hcomp := congrArg (fun x ↦ (E (SSet.yonedaEquiv.symm x)).val) he
          rw [value, value] at hcomp
          change fixedFamilyJoin _ ≫ fs = fixedFamilyJoin _ ≫ ft at hcomp
          have hcancel : fs = ft := (cancel_epi (fixedFamilyIso (fixedSimplex_base
            (⟨((⟨bs, fs, ws⟩ : PushforwardSimplex e₀ e₁ p n), ds), hs⟩ :
              (fixedFiber (strictPushforwardProj e₀ e₁ p) v).obj n))).hom).1 hcomp
          cases hcancel
          intro k x
          rfl
    apply Subtype.ext
    refine Prod.ext hz (SSet.yonedaEquiv.symm.injective ?_)
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro z
    let b := SSet.stdSimplex.isTerminalObj₀.from L ≫ v
    let F := E (SSet.yonedaEquiv.symm z)
    let f := fixedFamilySplit (b := b) rfl ≫ F.val
    have hf : f ≫ p = strictPullbackSnd b e₀ ≫ e₁ := by
      dsimp only [f]
      rw [Category.assoc, F.property, ← Category.assoc, fixedFamilySplit,
        CartesianMonoidalCategory.lift_fst, ← Category.assoc]
      rfl
    let w : PushforwardSimplex e₀ e₁ p n := ⟨b, f, hf⟩
    let d := SSet.yonedaEquiv (SSet.stdSimplex.isTerminalObj₀.from L)
    have hw : (strictPushforwardProj e₀ e₁ p).app n w = v.app n d := by
      change SSet.yonedaEquiv b = v.app n d
      rw [SSet.yonedaEquiv_comp]
    let s : (fixedFiber (strictPushforwardProj e₀ e₁ p) v).obj n := ⟨(w, d), hw⟩
    refine ⟨s, ?_⟩
    change fixedSectionApp s = z
    apply SSet.yonedaEquiv.symm.injective
    apply sectionSpace_hom_ext
    change (E (SSet.yonedaEquiv.symm (fixedSectionApp s))).val = F.val
    rw [value]
    change (fixedFamilyIso (e := e₀) (b := b) rfl).hom ≫
      (fixedFamilyIso (e := e₀) (b := b) rfl).inv ≫ F.val = F.val
    rw [Iso.hom_inv_id_assoc]

private def fixedShapeMap {K' K S : SSet.{u}} {e₀' : K' ⟶ S} {e₀ : K ⟶ S}
    (g : K' ⟶ K) (h₀ : g ≫ e₀ = e₀') (v : (Δ[0] : SSet.{u}) ⟶ S) :
    fixedShape e₀' v ⟶ fixedShape e₀ v :=
  strictPullbackLift (strictPullbackFst v e₀') (strictPullbackSnd v e₀' ≫ g) (by
    rw [Category.assoc, h₀]
    ext n x
    exact x.2)

private theorem fixedShapeMap_mono {K' K S : SSet.{u}} {e₀' : K' ⟶ S} {e₀ : K ⟶ S}
    (g : K' ⟶ K) [Mono g] (h₀ : g ≫ e₀ = e₀') (v : (Δ[0] : SSet.{u}) ⟶ S) :
    Mono (fixedShapeMap g h₀ v) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  refine (CategoryTheory.mono_iff_injective _).2 fun a b h ↦ ?_
  have hg : Mono (g.app n) := (NatTrans.mono_iff_mono_app _).1 ‹Mono g› n
  exact Subtype.ext (Prod.ext (congrArg (fun x ↦ x.1.1) h)
    ((CategoryTheory.mono_iff_injective _).1 hg (congrArg (fun x ↦ x.1.2) h)))

private def fixedRawRestriction {K' K S T C : SSet.{u}}
    {e₀' : K' ⟶ S} {e₁' : K' ⟶ T} {e₀ : K ⟶ S} {e₁ : K ⟶ T}
    (g : K' ⟶ K) (h₀ : g ≫ e₀ = e₀') (h₁ : g ≫ e₁ = e₁')
    (p : C ⟶ T) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    fixedFiber (strictPushforwardProj e₀ e₁ p) v ⟶ fixedFiber (strictPushforwardProj e₀' e₁' p) v :=
  fixedFiberMap (strictPushforwardPrecomp g h₀ h₁ p) (by ext n x; rfl) v

private theorem fixedRawRestriction_fibration {K' K S T C : SSet.{u}}
    {e₀' : K' ⟶ S} {e₁' : K' ⟶ T} {e₀ : K ⟶ S} {e₁ : K ⟶ T}
    (g : K' ⟶ K) [Mono g] (h₀ : g ≫ e₀ = e₀') (h₁ : g ≫ e₁ = e₁')
    (p : C ⟶ T) (hp : categoricalFibrations p) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    categoricalFibrations (fixedRawRestriction g h₀ h₁ p v) := by
  let k := fixedShapeMap g h₀ v
  let r := fixedRawRestriction g h₀ h₁ p v
  let : Mono k := fixedShapeMap_mono g h₀ v
  have w : k ≫ strictPullbackSnd v e₀ ≫ e₁ = strictPullbackSnd v e₀' ≫ e₁' := by
    change strictPullbackSnd v e₀' ≫ g ≫ e₁ = _
    rw [h₁]
  let := fixedSectionMap_isIso e₀ e₁ p v
  let := fixedSectionMap_isIso e₀' e₁' p v
  have he : r ≫ fixedSectionMap e₀' e₁' p v =
      fixedSectionMap e₀ e₁ p v ≫ sectionSpaceRestrictTo p k w := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    apply SSet.yonedaEquiv.symm.injective
    apply sectionSpace_hom_ext
    change (sectionSpaceHomEquiv p _ (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm (fixedSectionApp (r.app n s)))).val =
      (sectionSpaceHomEquiv p _ (stdSimplex.obj n.unop)
        (SSet.yonedaEquiv.symm ((sectionSpaceRestrictTo p k w).app n (fixedSectionApp s)))).val
    rw [← SSet.yonedaEquiv_symm_comp, sectionSpaceHomEquiv_restrictTo]
    simp only [fixedSectionApp, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    change fixedFamilyJoin (fixedSimplex_base (r.app n s)) ≫
      strictPullbackLift (strictPullbackFst s.1.1.base e₀')
        (strictPullbackSnd s.1.1.base e₀' ≫ g) _ ≫ s.1.1.fiber =
      (k ▷ stdSimplex.obj n.unop) ≫ fixedFamilyJoin (fixedSimplex_base s) ≫ s.1.1.fiber
    rw [← Category.assoc, ← Category.assoc (k ▷ stdSimplex.obj n.unop)]
    refine congrArg (· ≫ s.1.1.fiber) ?_
    apply strictPullback_hom_ext <;> rfl
  change categoricalFibrations r
  rw [← categoricalFibrations.cancel_right_of_respectsIso _ (fixedSectionMap e₀' e₁' p v),
    he, categoricalFibrations.cancel_left_of_respectsIso]
  exact categoricalFibrations_sectionSpaceRestrictTo hp k w


private theorem fixedFiberMap_mono {X Y S : SSet.{u}} {q : X ⟶ S} {r : Y ⟶ S}
    (f : X ⟶ Y) [Mono f] (h : f ≫ r = q) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    Mono (fixedFiberMap f h v) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  refine (CategoryTheory.mono_iff_injective _).2 fun a b h ↦ ?_
  have hf : Mono (f.app n) := (NatTrans.mono_iff_mono_app _).1 ‹Mono f› n
  exact Subtype.ext (Prod.ext
    ((CategoryTheory.mono_iff_injective _).1 hf (congrArg (fun x ↦ x.1.1) h))
    (congrArg (fun x ↦ x.1.2) h))

private abbrev fixedFullCondition {X S : SSet.{u}} (q : X ⟶ S)
    (v : (Δ[0] : SSet.{u}) ⟶ S) (P : X.HomotopyCategory → Prop) :
    ObjectProperty (fixedFiber q v).HomotopyCategory :=
  fun x ↦ P (HomotopyCategory.mk (HomotopyCategory.objEquiv x).1.1)

private def fixedFullIso {X S : SSet.{u}} (q : X ⟶ S) (v : (Δ[0] : SSet.{u}) ⟶ S)
    (P : X.HomotopyCategory → Prop) :
    fixedFiber ((fullSubcategory X P).ι ≫ q) v ≅ fullSubcategory (fixedFiber q v) (fixedFullCondition q v P) where
  hom :=
    { app _ := TypeCat.ofHom fun s ↦
        ⟨⟨(s.1.1.1, s.1.2), s.2⟩, (mem_fullSubcategory_obj _ _).2 fun i ↦
          (mem_fullSubcategory_obj _ _).1 s.1.1.2 i⟩
      naturality _ _ _ := rfl }
  inv :=
    { app _ := TypeCat.ofHom fun s ↦
        ⟨(⟨s.1.1.1, (mem_fullSubcategory_obj _ _).2 fun i ↦
          (mem_fullSubcategory_obj _ _).1 s.2 i⟩, s.1.1.2), s.1.2⟩
      naturality _ _ _ := rfl }
  hom_inv_id := by
    apply strictPullback_hom_ext <;> rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private theorem fixedFullInclusion_fibration {X S : SSet.{u}} (q : X ⟶ S)
    (v : (Δ[0] : SSet.{u}) ⟶ S) (P : X.HomotopyCategory → Prop)
    [(fixedFiber q v).Quasicategory] [(fixedFullCondition q v P).IsClosedUnderIsomorphisms] :
    categoricalFibrations (fixedFiberMap (r := q) (fullSubcategory X P).ι rfl v) := by
  have h := categoricalFibrations.comp_mem (fixedFullIso q v P).hom
    (fullSubcategory (fixedFiber q v) (fixedFullCondition q v P)).ι
    (categoricalFibrations.of_isIso _) (categoricalFibrations_fullSubcategory_ι _)
  exact h

private def strictPullbackCongrLeft {A B S : SSet.{u}} {a b : A ⟶ S}
    (h : a = b) (g : B ⟶ S) : strictPullback a g ≅ strictPullback b g where
  hom := strictPullbackLift (strictPullbackFst a g) (strictPullbackSnd a g) (by
    subst b
    ext n x
    exact x.2)
  inv := strictPullbackLift (strictPullbackFst b g) (strictPullbackSnd b g) (by
    subst b
    ext n x
    exact x.2)
  hom_inv_id := by apply strictPullback_hom_ext <;> rfl
  inv_hom_id := by apply strictPullback_hom_ext <;> rfl

private theorem fixedVertex_base {K S T C : SSet.{u}} {e₀ : K ⟶ S} {e₁ : K ⟶ T}
    {p : C ⟶ T} {v : (Δ[0] : SSet.{u}) ⟶ S}
    (s : (fixedFiber (strictPushforwardProj e₀ e₁ p) v) _⦋0⦌) :
    v = s.1.1.base := by
  refine Eq.trans ?_ (fixedSimplex_base s).symm
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    Category.id_comp]

private theorem fixedSectionApp_vertex {K S T C : SSet.{u}} {e₀ : K ⟶ S} {e₁ : K ⟶ T}
    {p : C ⟶ T} {v : (Δ[0] : SSet.{u}) ⟶ S}
    (s : (fixedFiber (strictPushforwardProj e₀ e₁ p) v) _⦋0⦌) :
    overVertexMap (strictPullbackSnd v e₀ ≫ e₁) p (fixedSectionApp s) =
      (strictPullbackCongrLeft (fixedVertex_base s) e₀).hom ≫ s.1.1.fiber := by
  unfold overVertexMap fixedSectionApp
  rw [Equiv.symm_apply_apply]
  let E := sectionSpaceHomEquiv p (strictPullbackSnd v e₀ ≫ e₁) (Δ[0] : SSet.{u})
  change lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ (E (E.symm _)).val = _
  rw [Equiv.apply_symm_apply, ← Category.assoc]
  refine congrArg (· ≫ s.1.1.fiber) ?_
  apply strictPullback_hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · change (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ fixedFamilyJoin _) ≫
      strictPullbackSnd s.1.1.base e₀ = strictPullbackSnd v e₀
    rw [Category.assoc]
    change lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
      fst (fixedShape e₀ v) Δ[0] ≫ strictPullbackSnd v e₀ = _
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]

private theorem inertSectionEdge_iff_of_iso {K C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} [InnerFibration p] {q : K ⟶ FinitePointed.nerve.{u}}
    [(sectionSpace p q).Quasicategory] {F G : (sectionSpace p q) _⦋0⦌}
    (i : HomotopyCategory.mk F ≅ HomotopyCategory.mk G) (e : (Δ[1] : SSet.{u}) ⟶ K) :
    isInertEdge p (e ≫ overVertexMap q p F) ↔ isInertEdge p (e ≫ overVertexMap q p G) := by
  have : (Over.mk p).left.Quasicategory := ‹C.Quasicategory›
  have : (overMappingSpace (Over.mk q) (Over.mk p)).Quasicategory := ‹(sectionSpace p q).Quasicategory›
  obtain ⟨H, _, hH⟩ := HigherAlgebra.Quasicategory.exists_homotopy_of_iso
    (X := Over.mk q) (Y := Over.mk p) i
  unfold isInertEdge
  rw [Category.assoc e, Category.assoc e, overVertexMap_comp, overVertexMap_comp]
  have vertex (z : (sectionSpace p q) _⦋0⦌) :
      overVertexMap q p z = (overMappingSpaceVertexEquiv (Over.mk q) (Over.mk p) z).left := rfl
  rw [vertex, vertex]
  exact and_congr_right fun _ ↦
    HigherAlgebra.Quasicategory.isCocartesianEdge_comp_iff_of_homotopy (q := p) H hH e

private abbrev markedPushforwardCondition {K S C : SSet.{u}}
    (e₀ : K ⟶ S) (e₁ : K ⟶ FinitePointed.nerve.{u}) (p : C ⟶ FinitePointed.nerve.{u})
    (mark : ((Δ[1] : SSet.{u}) ⟶ K) → Prop) :
    ObjectProperty (strictPushforward e₀ e₁ p).HomotopyCategory :=
  fun x ↦ ∀ e : (Δ[1] : SSet.{u}) ⟶ strictPullback (HomotopyCategory.objEquiv x).base e₀,
    mark (e ≫ strictPullbackSnd _ _) → isInertEdge p (e ≫ (HomotopyCategory.objEquiv x).fiber)

private theorem fixedMarkedCondition_iff {K S C : SSet.{u}}
    (e₀ : K ⟶ S) (e₁ : K ⟶ FinitePointed.nerve.{u}) (p : C ⟶ FinitePointed.nerve.{u})
    (v : (Δ[0] : SSet.{u}) ⟶ S) (mark : ((Δ[1] : SSet.{u}) ⟶ K) → Prop)
    (x : (fixedFiber (strictPushforwardProj e₀ e₁ p) v) _⦋0⦌) :
    fixedFullCondition (strictPushforwardProj e₀ e₁ p) v (markedPushforwardCondition e₀ e₁ p mark)
      (HomotopyCategory.mk x) ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ fixedShape e₀ v, mark (e ≫ strictPullbackSnd v e₀) →
        isInertEdge p (e ≫ overVertexMap (strictPullbackSnd v e₀ ≫ e₁) p (fixedSectionApp x)) := by
  let E := strictPullbackCongrLeft (fixedVertex_base x) e₀
  rw [fixedSectionApp_vertex]
  change (∀ e : (Δ[1] : SSet.{u}) ⟶ strictPullback x.1.1.base e₀,
    mark (e ≫ strictPullbackSnd _ _) → isInertEdge p (e ≫ x.1.1.fiber)) ↔
      (∀ e : (Δ[1] : SSet.{u}) ⟶ fixedShape e₀ v,
        mark (e ≫ strictPullbackSnd v e₀) → isInertEdge p (e ≫ E.hom ≫ x.1.1.fiber))
  constructor
  · intro hx e he
    exact Category.assoc e E.hom x.1.1.fiber ▸ hx (e ≫ E.hom) (by
      rwa [Category.assoc])
  · intro hx e he
    have hres := hx (e ≫ E.inv) (by rwa [Category.assoc])
    rwa [Category.assoc, Iso.inv_hom_id_assoc] at hres

private theorem fixedMarkedInclusion_fibration {K S C : SSet.{u}} [C.Quasicategory]
    (e₀ : K ⟶ S) (e₁ : K ⟶ FinitePointed.nerve.{u}) (p : C ⟶ FinitePointed.nerve.{u})
    (v : (Δ[0] : SSet.{u}) ⟶ S) (mark : ((Δ[1] : SSet.{u}) ⟶ K) → Prop) :
    categoricalFibrations
      (fixedFiberMap (r := strictPushforwardProj e₀ e₁ p)
        (fullSubcategory _ (markedPushforwardCondition e₀ e₁ p mark)).ι rfl v) := by
  let q := strictPullbackSnd v e₀ ≫ e₁
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have : (sectionSpace p q).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p q
  let c := fixedSectionMap e₀ e₁ p v
  have : IsIso c := fixedSectionMap_isIso e₀ e₁ p v
  have : (fixedFiber (strictPushforwardProj e₀ e₁ p) v).Quasicategory :=
    quasicategory_of_iso (asIso c)
  have : (fixedFullCondition (strictPushforwardProj e₀ e₁ p) v
      (markedPushforwardCondition e₀ e₁ p mark)).IsClosedUnderIsomorphisms := by
    constructor
    intro a b i ha
    apply (fixedMarkedCondition_iff e₀ e₁ p v mark (HomotopyCategory.objEquiv b)).2
    intro e he
    have hi : HomotopyCategory.mk (fixedSectionApp (HomotopyCategory.objEquiv a)) ≅
        HomotopyCategory.mk (fixedSectionApp (HomotopyCategory.objEquiv b)) :=
      (mapHomotopyCategory c).mapIso i
    exact (inertSectionEdge_iff_of_iso hi e).1
      ((fixedMarkedCondition_iff e₀ e₁ p v mark (HomotopyCategory.objEquiv a)).1 ha e he)
  exact fixedFullInclusion_fibration (strictPushforwardProj e₀ e₁ p) v _

private theorem fixedSubcomplexRestriction_fibration {K' K S C : SSet.{u}}
    {e₀' : K' ⟶ S} {e₀ : K ⟶ S}
    {e₁' : K' ⟶ FinitePointed.nerve.{u}} {e₁ : K ⟶ FinitePointed.nerve.{u}}
    (g : K' ⟶ K) [Mono g] (h₀ : g ≫ e₀ = e₀') (h₁ : g ≫ e₁ = e₁')
    (p : C ⟶ FinitePointed.nerve.{u}) (hp : categoricalFibrations p) (v : (Δ[0] : SSet.{u}) ⟶ S)
    (P : (strictPushforward e₀ e₁ p).Subcomplex) (Q : (strictPushforward e₀' e₁' p).Subcomplex)
    (f : (P : SSet.{u}) ⟶ (Q : SSet.{u})) (hf : f ≫ Q.ι = P.ι ≫ strictPushforwardPrecomp g h₀ h₁ p)
    (hb : f ≫ Q.ι ≫ strictPushforwardProj e₀' e₁' p = P.ι ≫ strictPushforwardProj e₀ e₁ p)
    (hP : categoricalFibrations (fixedFiberMap (r := strictPushforwardProj e₀ e₁ p) P.ι rfl v)) :
    categoricalFibrations (fixedFiberMap f hb v) := by
  let j := fixedFiberMap (r := strictPushforwardProj e₀' e₁' p) Q.ι rfl v
  have : Mono j := fixedFiberMap_mono _ _ _
  have he : fixedFiberMap f hb v ≫ j =
      fixedFiberMap (r := strictPushforwardProj e₀ e₁ p) P.ι rfl v ≫ fixedRawRestriction g h₀ h₁ p v := by
    apply strictPullback_hom_ext
    · change (strictPullbackFst _ _ ≫ f) ≫ Q.ι =
        (strictPullbackFst _ _ ≫ P.ι) ≫ strictPushforwardPrecomp g h₀ h₁ p
      rw [Category.assoc, Category.assoc, hf]
    · rfl
  have hcomp := categoricalFibrations.comp_mem _ _ hP (fixedRawRestriction_fibration g h₀ h₁ p hp v)
  rw [← he] at hcomp
  intro A B i hi
  have := hcomp i hi
  exact hasLiftingProperty_of_comp_mono i (fixedFiberMap f hb v) j

private theorem commModuleRestriction_fibration {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) (hp : categoricalFibrations p) :
    categoricalFibrations (commModuleRestriction p) := by
  have : Mono k0CommIncl.{u} := by
    have : nullToSemiInertFinStar.{u}.Faithful := ⟨fun h ↦ h⟩
    exact ReedyStage.mono_nerveMap_of_obj_injective nullToSemiInertFinStar fun a b h ↦ by
      have h' := congrArg SemiInertFinStar.arrow h
      cases a
      cases b
      cases h'
      rfl
  exact fixedSubcomplexRestriction_fibration k0CommIncl rfl rfl p hp commModuleBase
    (modTildeOperad p) (pAlgOperad p) (modTildeToPAlg p) (by ext n x; rfl) (by ext n x; rfl)
    (fixedMarkedInclusion_fibration kCommE0 kCommE1 p commModuleBase isInertKCommEdge)

private theorem assocModules_quasicategory {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) (hp : categoricalFibrations p) :
    (assocModules p).Quasicategory := by
  let v : (Δ[0] : SSet.{u}) ⟶ assocNerve.{u} :=
    SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u}))
  let q := (modTildeAssocOperad p).ι ≫ strictPushforwardProj kAssocE0 (kAssocE1 ≫ assocProj) p
  let r := (pAlgAssocOperad p).ι ≫ strictPushforwardProj k0AssocE0 (k0AssocE1 ≫ assocProj) p
  have h₀ : modTildeAssocToPAlg p ≫ r = q := by ext n x; rfl
  have h₁ : assocProdAlgToPAlg p ≫ r = fst assocNerve (assocAlgebras p : SSet.{u}) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      ((fst assocNerve (assocAlgebras p : SSet.{u})).app n x)) = _
    exact Equiv.apply_symm_apply _ _
  have hm : Mono k0AssocIncl.{u} := by
    let G : NullAssoc.{u} ⥤ SemiInertAssoc.{u} :=
      { obj := fun f ↦ ⟨f.arrow, fun _ x _ hx _ ↦ absurd (hx.symm.trans (f.isNull x)) (by simp)⟩
        map := fun α ↦ α }
    have : G.Faithful := ⟨fun h ↦ h⟩
    exact ReedyStage.mono_nerveMap_of_obj_injective G fun a b h ↦ by
      have h' := congrArg SemiInertAssoc.arrow h
      cases a
      cases b
      cases h'
      rfl
  have hf : categoricalFibrations (fixedFiberMap (modTildeAssocToPAlg p) h₀ v) := by
    have hcomp : k0AssocIncl ≫ kAssocE1 ≫ assocProj = k0AssocE1 ≫ assocProj :=
      (Category.assoc ..).symm
    exact fixedSubcomplexRestriction_fibration k0AssocIncl rfl hcomp p hp v
      (modTildeAssocOperad p) (pAlgAssocOperad p) (modTildeAssocToPAlg p) (by ext n x; rfl) h₀
      (fixedMarkedInclusion_fibration kAssocE0 (kAssocE1 ≫ assocProj) p v isInertKAssocEdge)
  have hpb := fixedFiberProjection_isPullback (modTildeAssocToPAlg p) (assocProdAlgToPAlg p) v h₀ h₁
  have hπ : categoricalFibrations
      (strictPullbackFst (assocModulesOperadToAssoc p) v ≫
        strictPullbackSnd (modTildeAssocToPAlg p) (assocProdAlgToPAlg p) ≫
          snd assocNerve (assocAlgebras p : SSet.{u})) :=
    categoricalFibrations.of_isPullback hpb hf
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have : (overMappingSpace (Over.mk assocProj.{u}) (Over.mk p)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p assocProj
  have : (assocAlgebras p : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hfπ : IsCategoricalFibration
      (strictPullbackFst (assocModulesOperadToAssoc p) v ≫
        strictPullbackSnd (modTildeAssocToPAlg p) (assocProdAlgToPAlg p) ≫
          snd assocNerve (assocAlgebras p : SSet.{u})) := by
    intro A B i mi hi
    exact hπ i ⟨mi, hi.categoricalEquivalences⟩
  let π : assocModules p ⟶ (assocAlgebras p : SSet.{u}) :=
    strictPullbackFst (assocModulesOperadToAssoc p) v ≫
      strictPullbackSnd (modTildeAssocToPAlg p) (assocProdAlgToPAlg p) ≫
        snd assocNerve (assocAlgebras p : SSet.{u})
  have : InnerFibration π := hfπ.innerFibration
  exact SSet.quasicategory_of_innerFibration π

-- This is the restriction argument checked in the HA 4.5.1.4 draft. The repleteness argument
-- uses the same transport of marked edges as the fixed commutative section space above.
section

variable {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})

private theorem precomp_eq_sectionSpaceRestrictTo {A B : SSet.{u}}
    (f : A ⟶ B) {q : B ⟶ FinitePointed.nerve.{u}} {r : A ⟶ FinitePointed.nerve.{u}}
    (w : f ≫ q = r) :
    overMappingSpacePrecomp r q f w p = sectionSpaceRestrictTo p f w := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.yonedaEquiv.symm.injective
  apply sectionSpace_hom_ext
  change (sectionSpaceHomEquiv p r (stdSimplex.obj n.unop)
    (SSet.yonedaEquiv.symm ((overMappingSpacePrecomp r q f w p).app n x))).val =
      (sectionSpaceHomEquiv p r (stdSimplex.obj n.unop)
        (SSet.yonedaEquiv.symm ((sectionSpaceRestrictTo p f w).app n x))).val
  rw [← SSet.yonedaEquiv_symm_comp (f := sectionSpaceRestrictTo p f w),
    sectionSpaceHomEquiv_restrictTo]
  change (sectionSpaceHomEquiv p r (stdSimplex.obj n.unop)
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
      ((sectionSpaceHomEquiv p r (stdSimplex.obj n.unop)).symm _)))).val = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem aInfLeftModules_inclusion_fibration
    [C.Quasicategory] [InnerFibration p] : categoricalFibrations (aInfLeftModules p).ι := by
  let A := overMappingSpace (Over.mk γProj.{u}) (Over.mk p)
  have hq : (sectionSpace p γProj.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p γProj
  have : A.Quasicategory := hq
  let P : ObjectProperty A.HomotopyCategory := fun z ↦
    HomotopyCategory.objEquiv z ∈ (aInfLeftModules p).obj (op ⦋0⦌)
  have : P.IsClosedUnderIsomorphisms := by
    constructor
    intro a b e ha
    have inert_iff (s : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u} ⊗ Δ[1]) :
        isInertEdge p (s ≫ overVertexMap γProj p (HomotopyCategory.objEquiv a)) ↔
          isInertEdge p (s ≫ overVertexMap γProj p (HomotopyCategory.objEquiv b)) :=
      inertSectionEdge_iff_of_iso (q := γProj) (p := p) e s
    change _ ∈ (aInfLeftModules p).obj (op ⦋0⦌) at ha ⊢
    delta aInfLeftModules at ha ⊢
    rw [mem_fullSubcategory_obj_zero] at ha ⊢
    have unwrap (c : A.HomotopyCategory) :
        HomotopyCategory.objEquiv (HomotopyCategory.mk (HomotopyCategory.objEquiv c)) =
          HomotopyCategory.objEquiv c := rfl
    simp only [unwrap] at ha ⊢
    exact ⟨fun s hs ↦ (inert_iff (s ≫ deltaOpInclOne)).1 (by simpa only [Category.assoc] using ha.1 s hs),
      fun m n α hα hlast ↦ (inert_iff _).1 (ha.2.1 m n α hα hlast),
      fun n ↦ (inert_iff _).1 (ha.2.2 n)⟩
  have hFull : fullSubcategory A P = aInfLeftModules p := by
    delta aInfLeftModules
    congr 1
    funext z
    exact propext (mem_fullSubcategory_obj_zero _ _)
  rw [← hFull]
  exact categoricalFibrations_fullSubcategory_ι P

private theorem lmodAInfToAlgAInf_fibration
    [C.Quasicategory] [InnerFibration p] (hp : categoricalFibrations p) :
    categoricalFibrations (lmodAInfToAlgAInf p) := by
  let : Mono deltaOpInclOne.{u} := by delta deltaOpInclOne; infer_instance
  have h := categoricalFibrations_sectionSpaceRestrictTo hp deltaOpInclOne.{u}
    deltaOpInclOne_comp_γProj
  rw [← precomp_eq_sectionSpaceRestrictTo p] at h
  have hcomp := categoricalFibrations.comp_mem _ _
    (aInfLeftModules_inclusion_fibration p) h
  have hw : lmodAInfToAlgAInf p ≫ (aInfAlgebras p).ι =
      (aInfLeftModules p).ι ≫ overMappingSpacePrecomp cutProj γProj deltaOpInclOne
        deltaOpInclOne_comp_γProj p := by
    delta lmodAInfToAlgAInf
    delta overMappingSpacePrecompLift
    exact Subcomplex.lift_ι _ _
  rw [← hw] at hcomp
  intro X Y i hi
  have := hcomp i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  let ambient : CommSq f i (lmodAInfToAlgAInf p ≫ (aInfAlgebras p).ι) (g ≫ (aInfAlgebras p).ι) :=
    ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  refine CommSq.HasLift.mk' ⟨ambient.lift, ambient.fac_left, ?_⟩
  apply (cancel_mono (aInfAlgebras p).ι).1
  exact (Category.assoc ..).trans ambient.fac_right

end

public section

/-- Higher Algebra, Construction 4.5.1.3. -/
theorem commModuleToAInfLeftModule : HASpec.commModuleToAInfLeftModule.{u} := by
  intro C _ p hp
  have hpF := Operad.HasInertLifts.categoricalFibrations hp.1
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have : (overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  have : (overMappingSpace (Over.mk cutProj.{u}) (Over.mk p)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  have : (overMappingSpace (Over.mk γProj.{u}) (Over.mk p)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  have : (overMappingSpace (Over.mk step1Proj.{u}) (Over.mk p)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  have : (commAlgebras p : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hleft : IsCategoricalFibration (commModulesToCAlg p) :=
    commModulesToCAlg_fibration_of_fixed p (commModuleRestriction_fibration p hpF)
  have : InnerFibration (commModulesToCAlg p) := hleft.innerFibration
  have hright : IsCategoricalFibration (lmodAInfToAlgAInf p) := by
    intro A B i mi hi
    exact lmodAInfToAlgAInf_fibration p hpF i ⟨mi, hi.categoricalEquivalences⟩
  exact ⟨⟨SSet.quasicategory_of_innerFibration (commModulesToCAlg p)⟩,
    ⟨assocModules_quasicategory p hpF⟩, ⟨fullSubcategory_quasicategory _⟩,
    ⟨fullSubcategory_quasicategory _⟩, ⟨inferInstance⟩, ⟨fullSubcategory_quasicategory _⟩,
    hleft, hright, rfl, commModSquare_w p⟩

end

end HABook
