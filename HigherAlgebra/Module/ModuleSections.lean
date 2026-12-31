module

public import HigherAlgebra.Module.FixedAlgebraFibration
public import HigherAlgebra.Module.ForgetfulFibration
import HigherAlgebra.Module.LeftModuleReflection
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.AlgebraLimits.Reflection
import HigherAlgebra.Operad.DiagramOperad
import HigherAlgebra.Operad.Generalized.InertProducts
import HigherAlgebra.Quasicategory.CocartesianFamilyExtension
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Left modules over a fixed algebra as sections
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsLocallyCocartesianEdge)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SliceClassification (homEdge)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra

open LeftModuleOperators

/-! ### Edges and homotopies -/

section Edges

variable {K Y S : SSet.{u}} [Y.Quasicategory] [S.Quasicategory] {q : Y ⟶ S} [InnerFibration q]

/-- Let `H` be a homotopy that is coCartesian at the source of an edge `e` and an equivalence at the
target of `e`. The two ends of `H` send `e` to coCartesian edges at the same time. -/
private theorem isCocartesianEdge_comp_iff_of_homotopy {F G : K ⟶ Y} (H : SSet.Homotopy F G)
    {x y : K _⦋0⦌} (e : Edge x y)
    (hx : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge H x).edge))
    (hy : IsIso (homMk (homEdge H y))) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge ≫ F) ↔
      IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge ≫ G) := by
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  obtain ⟨g, ⟨τ⟩⟩ := exists_compStruct (e.map F) (homEdge H y)
  have hg := homMk_comp_homMk τ
  obtain ⟨σ⟩ := nonempty_compStruct_iff.2
    ((HigherToposTheory.SliceClassification.homEdge_naturality H e).symm.trans hg)
  have hs := isCocartesianEdge_iff_of_compStruct (p := q) σ hx
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ hs.symm
  · exact (isCocartesianEdge_iff_of_compStruct τ h).1
      (isCocartesianEdge_of_isIso_homMk q (homEdge H y))
  · obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (homEdge H y)).1 hy
    have : IsIso (homMk I.inv) :=
      (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.invStructInv⟩
    obtain ⟨ρ⟩ := nonempty_compStruct_iff.2 (show homMk g ≫ homMk I.inv = homMk (e.map F) by
      rw [← hg, Category.assoc, homMk_comp_homMk I.homInvId, HomotopyCategory.homMk_id,
        Category.comp_id])
    exact (isCocartesianEdge_iff_of_compStruct ρ h).1 (isCocartesianEdge_of_isIso_homMk q I.inv)

/-- A coCartesian edge over a constant edge is an equivalence. -/
private theorem isIso_homMk_of_comp_eq_const {x y : Y _⦋0⦌} (d : Edge x y)
    (hd : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge)) {s : S _⦋0⦌}
    (h : SSet.yonedaEquiv.symm d.edge ≫ q = SSet.const s) : IsIso (homMk d) := by
  rw [SSet.yonedaEquiv_symm_comp] at h
  have hs : SSet.yonedaEquiv.symm (Edge.id s).edge = SSet.const s := by
    refine (stdSimplex.σ_comp_yonedaEquiv_symm _ _).symm.trans ?_
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
    (nonempty_invStruct_of_isCocartesianEdge (p := q) d hd
      ⟨(Edge.InvStruct.invStructId s).ofEq (SSet.yonedaEquiv.symm.injective (hs.trans h.symm))⟩)

end Edges

/-! ### Sections that are left modules -/

section Criterion

variable {X : SSet.{u}} {q : X ⟶ nerve LeftModuleOperators.{u}}
  {A : nerve FiberOrderedOperators.{u} ⟶ X} {hA : A ≫ q = associativeInclusion}
  [X.Quasicategory] (hq : IsCocartesianFibration q)
  (hX : IsInfinityOperad (q ≫ leftModuleOperad))

include hq in
/-- A section of `FixedAlgebra hA` sends inert morphisms to objects of the associative operad to
coCartesian edges of `X`. -/
private theorem isCocartesianEdge_of_isInert_ofAssociative
    (hA' : ∀ {y z : FiberOrderedOperators.{u}} (e : y ⟶ z),
      FinitePointed.IsInert (projection.map (ofAssociative.map e)) →
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (nerve.edgeMk e).edge ≫ A))
    (x : nerve LeftModuleOperators.{u} ⟶ FixedAlgebra hA) (hx : x ≫ FixedAlgebra.base hA = 𝟙 _)
    {s : LeftModuleOperators.{u}} {z : FiberOrderedOperators.{u}} (g : s ⟶ ofAssociative.obj z)
    (hg : FinitePointed.IsInert (projection.map g)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm (operatorEdge g).edge ≫
      x ≫ FixedAlgebra.object hA) := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have h₁ : ι₁ ≫ x ▷ _ ≫ FixedAlgebra.arrow hA = algebraRetraction ≫ A := by
    rw [ι₁_comp_assoc, FixedAlgebra.ι₁_arrow, reassoc_of% hx]
  let H : SSet.Homotopy (x ≫ FixedAlgebra.object hA) (algebraRetraction ≫ A) :=
    ⟨x ▷ _ ≫ FixedAlgebra.arrow hA, (ι₀_comp_assoc _ _).trans (congrArg (x ≫ ·) (FixedAlgebra.ι₀_arrow hA)),
      h₁,
      ((SSet.Subcomplex.isInitialBot).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩
  have hH (v) : SSet.yonedaEquiv.symm (homEdge H v).edge =
      lift (SSet.const v) (𝟙 _) ≫ x ▷ _ ≫ FixedAlgebra.arrow hA :=
    HigherToposTheory.SliceClassification.homEdge_yoneda _ _
  have hH' (v) : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge H v).edge) := by
    rw [hH, lift_whiskerRight_assoc, SSet.const_comp]
    exact FixedAlgebra.isCocartesianEdge_arrow _ _
  refine (isCocartesianEdge_comp_iff_of_homotopy H (operatorEdge g) (hH' _) ?_).2 ?_
  · refine isIso_homMk_of_comp_eq_const (q := q) _ (hH' _)
      (s := ComposableArrows.mk₀ (ofAssociative.obj z)) ?_
    have key {t} (v) (hv : associativeInclusion.app (op ⦋0⦌) v = t) :
        SSet.yonedaEquiv.symm (homEdge H t).edge ≫ q = SSet.const t := by
      subst hv
      rw [hH, Category.assoc, Category.assoc, FixedAlgebra.arrow_comp, ← comp_whiskerRight_assoc,
        hx, id_whiskerRight, Category.id_comp, ← SSet.const_comp, ← lift_whiskerRight_assoc,
        reflection.reflectionHomotopy.whiskerRight_homotopy, lift_fst_assoc, SSet.const_comp]
    exact key _ (nerveMap_app_mk₀ ofAssociative z)
  · have h : SSet.yonedaEquiv.symm (operatorEdge g).edge ≫ algebraRetraction =
        SSet.yonedaEquiv.symm (nerve.edgeMk (reflection.functor.map g)).edge :=
      (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
        (nerveMap_app_mk₁ reflection.functor g))
    rw [reassoc_of% h]
    refine hA' _ (isInert_of_reflection_unit_comp _ ?_)
    have h' : reflection.unit s ≫ ofAssociative.map (reflection.functor.map g) =
        g ≫ reflection.unit _ := reflection.unit_lift _
    have h'' : FinitePointed.IsInert (projection.map (g ≫ reflection.unit (ofAssociative.obj z))) := by
      rw [Functor.map_comp]
      exact hg.comp (isInert_reflection_unit _)
    exact (congrArg (fun k ↦ FinitePointed.IsInert (projection.map k)) h').mpr h''

include hq hX in
/-- The underlying section of a section of `FixedAlgebra hA` is a map of ∞-operads if and only if
the section sends inert morphisms with target `m` to locally coCartesian edges. -/
theorem isOperadMap_object_iff
    (hA' : IsOperadMap (associativeInclusion ≫ leftModuleOperad) (q ≫ leftModuleOperad) A)
    (x : nerve LeftModuleOperators.{u} ⟶ FixedAlgebra hA) (hx : x ≫ FixedAlgebra.base hA = 𝟙 _) :
    IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad) (x ≫ FixedAlgebra.object hA) ↔
      ∀ {s : LeftModuleOperators.{u}} (g : s ⟶ moduleColor),
        FinitePointed.IsInert (projection.map g) → IsLocallyCocartesianEdge (FixedAlgebra.base hA)
          (SSet.yonedaEquiv.symm (operatorEdge g).edge ≫ x) := by
  have hF : (x ≫ FixedAlgebra.object hA) ≫ q = 𝟙 _ := by
    rw [Category.assoc, FixedAlgebra.object_comp, hx]
  have hO : HasInertLifts leftModuleOperad.{u} := isInfinityOperad_leftModule.1
  have hid : IsOperadMap (𝟙 _ ≫ leftModuleOperad) leftModuleOperad (𝟙 (nerve LeftModuleOperators)) :=
    ⟨rfl, fun e he ↦ by rwa [Category.comp_id, ← Category.id_comp leftModuleOperad]⟩
  refine ⟨fun h s g hg ↦ ?_, fun h ↦ ?_⟩
  · refine (FixedAlgebra.isLocallyCocartesianEdge_base_iff hA hq hX (operatorEdge g) _ ?_).2 ?_
    · rw [Category.assoc, hx, Category.comp_id]
    · rw [Category.assoc]
      exact (isOperadMap_iff_isCocartesianEdge hO hq hid hF).1 h _
        (by rw [Category.id_comp]; exact isInertEdge_operatorEdge g hg)
  · have hA'' {y z : FiberOrderedOperators.{u}} (e : y ⟶ z)
        (he : FinitePointed.IsInert (projection.map (ofAssociative.map e))) :
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (nerve.edgeMk e).edge ≫ A) := by
      obtain ⟨_, hi, -⟩ := LeftModuleOperators.exists_isOperadicReflection.{u}
      exact (isOperadMap_iff_isCocartesianEdge hO hq hi.isOperadMap hA).1 hA' _
        (isInertEdge_ofAssociative e he)
    have hr : (x ≫ FixedAlgebra.object hA) ≫ q ≫ leftModuleOperad = 𝟙 _ ≫ leftModuleOperad := by
      rw [← Category.assoc, hF]
    have hO' : HasInertLifts (𝟙 _ ≫ leftModuleOperad.{u}) := by rwa [Category.id_comp]
    refine ⟨hr, (forall_isInertEdge_iff_forall_ρ hO' hX.1 hX.2.1 hr).2 fun N i e he he' ↦ ?_⟩
    rw [Category.id_comp] at he he'
    refine (HasInertLifts.isInertEdge_comp_iff hO hq).2 ⟨by rwa [Category.assoc, hF, Category.comp_id], ?_⟩
    obtain ⟨s, ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩⟩ := exists_operatorEdge_eq_of_isInertEdge e he' i he
    · exact isCocartesianEdge_of_isInert_ofAssociative hq hA'' x hx g hg
    · have h := (FixedAlgebra.isLocallyCocartesianEdge_base_iff hA hq hX (operatorEdge g) _
        (by rw [Category.assoc, hx, Category.comp_id])).1 (h g hg)
      rwa [Category.assoc] at h

end Criterion

end HigherAlgebra
