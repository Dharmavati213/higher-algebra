module

public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
public import HigherAlgebra.Quasicategory.ArrowTargetPullback
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.CocartesianSectionPullback
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
public import HigherToposTheory.Chapter7.LeftAdjointableSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import HigherAlgebra.Quasicategories.RepresentedMorphisms

/-!
# Sections of correspondences over the interval

Let `p : M ⟶ Δ[1]` be a correspondence. This file has two parts.

* A section of `p` has an edge of `M`, called `sectionEdge`. A map `s` of correspondences over the
  interval induces a map `sectionsMap s` of the quasicategories of sections. If `s` is an
  equivalence of Cartesian fibrations, then so is `sectionsMap s`.
* For a functor `g : D ⟶ A`, HigherToposTheory defines the correspondence `totalOver g` with the
  fibers `A` and `D`. Its sections are the arrows of `A` with target in the image of `g`. The map
  `arrowSections g` gives the isomorphism with `arrowTargetPullback g`. It is compatible with the
  values at the two ends. The section of an arrow is a Cartesian edge if and only if the arrow is an
  equivalence.
-/

public noncomputable section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite
  HigherToposTheory
open HigherToposTheory.CartesianIntervalCorrespondence
open HigherToposTheory.UniversalToposSheafMorphisms (IsEquivalenceEdge.comp_functor)
open HigherToposTheory.HypercoverFiniteRefinement (rcurry rcurry_runcurry runcurry
  runcurry_comp_left runcurry_rcurry)
open HigherToposTheory.IntervalCorrespondence (intervalEdge intervalFace)
open LeanFormalizations.Quasicategories (arrowEndpoint functionSpaceDiagramPoint
  sectionSpaceHomEquiv_comp_postcompose sectionSpacePostcompose stdSimplex_hom_ext_on_vertices)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A D K K' : SSet.{u}}

section Sections

variable {M : SSet.{u}} (p : M ⟶ (Δ[1] : SSet.{u}))

/-- The edge of the total space that is the value of a section on the interval. -/
@[expose] def sectionEdge (s : (correspondenceSections p) _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ M :=
  (SSet.functionSpaceVertexEquiv _ M).symm ((pullback.fst ((ihom (Δ[1] : SSet.{u})).map p)
    (functionSpaceDiagramPoint (𝟙 (Δ[1] : SSet.{u})))).app (op ⦋0⦌) s)

private theorem runcurry_comp_fst (a : K ⟶ correspondenceSections p) :
    runcurry (a ≫ pullback.fst _ _) = sectionsCylinder a := rfl

/-- The edge of a member of a family of sections is a component of the cylinder of the family. -/
theorem sectionEdge_app (a : K ⟶ correspondenceSections p) (k : K _⦋0⦌) :
    sectionEdge p (a.app (op ⦋0⦌) k) = intervalEdge k ≫ sectionsCylinder a := by
  rw [← rcurry_app, ← runcurry_comp_fst, rcurry_runcurry]
  rfl

variable {p} {N : SSet.{u}} {q : N ⟶ (Δ[1] : SSet.{u})} (s : N ⟶ M) (hs : s ≫ p = q)

/-- The map of sections given by a map of correspondences over the interval. -/
@[expose] def sectionsMap : correspondenceSections q ⟶ correspondenceSections p :=
  sectionSpacePostcompose q p s hs (𝟙 (Δ[1] : SSet.{u}))

private theorem sectionsCylinder_comp_sectionsMap (a : K ⟶ correspondenceSections q) :
    sectionsCylinder (a ≫ sectionsMap s hs) = sectionsCylinder a ≫ s := by
  rw [sectionsCylinder, sectionsCylinder, sectionsMap, Category.assoc]
  exact congrArg ((β_ K (Δ[1] : SSet.{u})).hom ≫ ·)
    (sectionSpaceHomEquiv_comp_postcompose q p s hs (𝟙 _) a)

/-- The edge of the image of a section is the image of its edge. -/
theorem sectionEdge_sectionsMap (x : (correspondenceSections q) _⦋0⦌) :
    sectionEdge p ((sectionsMap s hs).app (op ⦋0⦌) x) = sectionEdge q x ≫ s := by
  have h := sectionEdge_app p (𝟙 _ ≫ sectionsMap s hs) x
  rw [sectionsCylinder_comp_sectionsMap, ← Category.assoc, ← sectionEdge_app] at h
  exact h

/-- The map of sections is compatible with the evaluations at the ends of the interval. -/
theorem sectionsMap_evaluation (i : Fin 2) :
    sectionsMap s rfl ≫ correspondenceEvaluation p i =
      correspondenceEvaluation (s ≫ p) i ≫ correspondenceFiberMap s p i := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h := comp_correspondenceEvaluation_fst (𝟙 (correspondenceSections (s ≫ p))) i
  rw [Category.assoc, comp_correspondenceEvaluation_fst, ← Category.id_comp (sectionsMap s rfl),
    sectionsCylinder_comp_sectionsMap, ← Category.assoc, ← h, Category.id_comp, Category.assoc,
    Category.assoc, correspondenceFiberMap_fst]

/-- The sections of a Cartesian fibration over the interval form a quasicategory. -/
theorem quasicategory_correspondenceSections (hp : IsCartesianFibration p) :
    (correspondenceSections p).Quasicategory := by
  have := (isCartesianFibration_ihom_map hp (Δ[1] : SSet.{u})).1
  have : SSet.InnerFibration (pullback.snd ((ihom (Δ[1] : SSet.{u})).map p)
      (functionSpaceDiagramPoint (𝟙 (Δ[1] : SSet.{u})))) := inferInstance
  exact SSet.quasicategory_of_innerFibration (pullback.snd ((ihom (Δ[1] : SSet.{u})).map p)
    (functionSpaceDiagramPoint (𝟙 (Δ[1] : SSet.{u}))))

/-- Isomorphic sections have homotopic edges in the total space. -/
theorem areHomotopic_sectionEdge [M.Quasicategory] {x y : (correspondenceSections p) _⦋0⦌}
    (e : mk x ≅ mk y) : AreHomotopic (sectionEdge p x) (sectionEdge p y) := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  refine Quotient.sound ⟨?_⟩
  simp only [sectionEdge, Equiv.apply_symm_apply]
  exact (SSet.mapHomotopyCategory (pullback.fst ((ihom (Δ[1] : SSet.{u})).map p)
    (functionSpaceDiagramPoint (𝟙 (Δ[1] : SSet.{u}))))).mapIso e

/-- An equivalence of Cartesian fibrations over the interval induces an equivalence of the
quasicategories of sections. -/
theorem categoricalEquivalences_sectionsMap (hp : IsCartesianFibration p)
    (hq : IsCartesianFibration q) (h : SSet.categoricalEquivalences s) :
    SSet.categoricalEquivalences (sectionsMap s hs) := by
  have := hp.1
  have := hq.1
  have : M.Quasicategory := SSet.quasicategory_of_innerFibration p
  have : N.Quasicategory := SSet.quasicategory_of_innerFibration q
  have hF {X : SSet.{u}} {r : X ⟶ (Δ[1] : SSet.{u})} (hr : IsCartesianFibration r) :=
    SSet.categoricalFibrations_le_quasicategoryIsofibrations _
      (isCartesianFibration_ihom_map hr (Δ[1] : SSet.{u})).categoricalFibrations
  refine categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback _ _).flip
    (IsPullback.of_hasPullback _ _).flip (hF hq) (hF hp)
    (r := 𝟙 _) (p := 𝟙 _) (q := (ihom (Δ[1] : SSet.{u})).map s)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ?_ (SSet.categoricalEquivalences.id_mem _) (SSet.categoricalEquivalences.id_mem _)
    (h.ihom_map _) ?_ ?_
  · rw [← Functor.map_comp, hs, Category.comp_id]
  · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
  · exact pullback.lift_fst _ _ _

end Sections

/-! ### The correspondence of a functor -/

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm i

private theorem mem_final_iff {n : ℕ} (x : (Δ[1] : SSet.{u}) _⦋n⦌) :
    x ∈ final.obj (op ⦋n⦌) ↔
      x = (SSet.const (vertex 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app (op ⦋n⦌) x := by
  rw [SSet.stdSimplex.mem_face_iff]
  simp only [Finset.mem_singleton]
  refine ⟨fun h => SSet.stdSimplex.ext _ _ fun i => h i, fun h i => ?_⟩
  rw [h]
  rfl

private theorem colored_ι_hom (B : Over (Δ[1] : SSet.{u})) :
    (colored B).ι ≫ B.hom = SSet.const (vertex 1) := by
  apply NatTrans.ext
  funext ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  exact fun x => (mem_final_iff _).1 x.2

/-- A map over the interval into the final color. -/
private def coloredLift {B : Over (Δ[1] : SSet.{u})} (f : K ⟶ B.left)
    (hf : f ≫ B.hom = SSet.const (vertex 1)) : K ⟶ (colored B : SSet.{u}) :=
  SSet.Subcomplex.lift f (by
    rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
    exact (mem_final_iff _).2 (ConcreteCategory.congr_hom (congr_app hf (op ⦋n⦌)) x))

private theorem coloredLift_ι {B : Over (Δ[1] : SSet.{u})} (f : K ⟶ B.left)
    (hf : f ≫ B.hom = SSet.const (vertex 1)) : coloredLift f hf ≫ (colored B).ι = f :=
  SSet.Subcomplex.lift_ι _ _

private theorem colored_prism_ι : (colored (prism K)).ι =
    ((colored (prism K)).ι ≫ fst K (Δ[1] : SSet.{u})) ≫ SSet.ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ((colored_ι_hom (prism K)).trans ?_)
  rw [Category.assoc, Category.assoc]
  exact (SSet.comp_const _ _).symm

/-- The end of the cylinder, as a map to its final color. -/
private def finalEnd (K : SSet.{u}) : K ⟶ (colored (prism K) : SSet.{u}) :=
  coloredLift (B := prism K) SSet.ι₁ (lift_snd _ _)

private theorem finalEnd_ι : finalEnd K ≫ (colored (prism K)).ι = SSet.ι₁ :=
  coloredLift_ι _ _

private theorem ι_fst_finalEnd :
    (colored (prism K)).ι ≫ fst K (Δ[1] : SSet.{u}) ≫ finalEnd K = 𝟙 _ := by
  rw [← cancel_mono (colored (prism K)).ι, Category.assoc, Category.assoc, finalEnd_ι,
    Category.id_comp, ← Category.assoc]
  exact colored_prism_ι.symm

variable (g : D ⟶ A)

/-- The map from the cylinder on the arrows with target in the image of `g` to the correspondence
of `g`. -/
private def familyOver : prism (arrowTargetPullback g) ⟶ totalOver g :=
  (probeEquiv g _).symm
    { base := runcurry (pullback.fst (arrowEndpoint A 1) g)
      label := (colored (prism _)).ι ≫ fst _ _ ≫ pullback.snd (arrowEndpoint A 1) g
      comm := by
        rw [colored_prism_ι, Category.assoc, ι₁_runcurry, pullback.condition,
          ← colored_prism_ι]
        simp only [Category.assoc] }

private theorem familyOver_base :
    (probeEquiv g _ (familyOver g)).base = runcurry (pullback.fst (arrowEndpoint A 1) g) :=
  congrArg Probe.base (Equiv.apply_symm_apply _ _)

private theorem familyOver_label : (probeEquiv g _ (familyOver g)).label =
    (colored (prism _)).ι ≫ fst _ _ ≫ pullback.snd (arrowEndpoint A 1) g :=
  congrArg Probe.label (Equiv.apply_symm_apply _ _)

/-- The family of sections of the correspondence of `g : D ⟶ A` that is parametrized by the objects
`d` of `D` with an arrow `a ⟶ g(d)` of `A`. The section of the arrow has the value `a` at `0` and
the value `d` at `1`. -/
def arrowSections : arrowTargetPullback g ⟶ correspondenceSections (totalOver g).hom :=
  sectionsOfCylinder (familyOver g).left (Over.w (familyOver g))

private theorem sectionsCylinder_arrowSections :
    sectionsCylinder (arrowSections g) = (familyOver g).left :=
  sectionsCylinder_sectionsOfCylinder _ _

private def prismMap (a : K ⟶ K') : prism K ⟶ prism K' :=
  Over.homMk (a ▷ (Δ[1] : SSet.{u})) (whiskerRight_snd _ _)

/-- The correspondence of a functor has the arrows with target in the image of the functor as its
sections. -/
theorem isIso_arrowSections : IsIso (arrowSections g) := by
  refine isIso_of_yoneda_map_bijective _ fun K => ⟨fun a b h => ?_, fun s => ?_⟩
  · have h' : prismMap a ≫ familyOver g = prismMap b ≫ familyOver g := by
      apply Over.OverMorphism.ext
      have := congrArg sectionsCylinder h
      rwa [sectionsCylinder_naturality, sectionsCylinder_naturality,
        sectionsCylinder_arrowSections] at this
    have hb := congrArg (fun t => (probeEquiv g _ t).base) h'
    have hl := congrArg (fun t => (probeEquiv g _ t).label) h'
    simp only [probeEquiv_precomp_base, probeEquiv_precomp_label, familyOver_base,
      familyOver_label, coloredMap_ι_assoc] at hb hl
    apply pullback.hom_ext
    · have := congrArg rcurry hb
      change rcurry (a ▷ _ ≫ _) = rcurry (b ▷ _ ≫ _) at this
      rwa [← runcurry_comp_left, ← runcurry_comp_left, rcurry_runcurry,
        rcurry_runcurry] at this
    · have := congrArg (finalEnd K ≫ ·) hl
      simp only [← Category.assoc, finalEnd_ι] at this
      exact this
  · let t : prism K ⟶ totalOver g := Over.homMk (sectionsCylinder s) (sectionsCylinder_comp s)
    let P := probeEquiv g _ t
    let a : K ⟶ arrowTargetPullback g :=
      pullback.lift (rcurry P.base) (finalEnd K ≫ P.label) (by
        rw [rcurry_arrowEndpoint_one, Category.assoc, ← P.comm, ← Category.assoc,
          finalEnd_ι])
    refine ⟨a, sectionsCylinder_injective ?_⟩
    rw [sectionsCylinder_naturality, sectionsCylinder_arrowSections]
    suffices h : prismMap a ≫ familyOver g = t from congrArg Over.Hom.left h
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, familyOver_base]
      change a ▷ _ ≫ runcurry _ = P.base
      rw [← runcurry_comp_left, pullback.lift_fst, runcurry_rcurry]
    · rw [probeEquiv_precomp_label, familyOver_label, coloredMap_ι_assoc]
      change (colored (prism K)).ι ≫ a ▷ _ ≫ fst _ _ ≫ _ = P.label
      rw [whiskerRight_fst_assoc, pullback.lift_snd]
      simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫ P.label) ι_fst_finalEnd

/-- The section of an arrow with target in the image of the functor has the object of `D` as its
value at `1`. -/
theorem arrowSections_evaluation_one : arrowSections g ≫ correspondenceEvaluation _ 1 =
    pullback.snd (arrowEndpoint A 1) g ≫ (targetFiberIso g).hom := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, comp_correspondenceEvaluation_fst, sectionsCylinder_arrowSections,
    Category.assoc]
  have ht : (targetFiberIso g).hom ≫ pullback.fst _ _ =
      intervalFace D 1 ≫ (cylinderOver g).left := by
    rw [← associatedRightCylinder_hom]
    exact (associatedRightCylinder g).atTarget.symm
  rw [ht]
  let Y := arrowTargetPullback g
  let B : Over (Δ[1] : SSet.{u}) := Over.mk (SSet.const (vertex 1) : Y ⟶ Δ[1])
  let a : B ⟶ prism Y := Over.homMk (lift (𝟙 Y) (SSet.const (vertex 1))) (lift_snd _ _)
  let b : B ⟶ prism D := Over.homMk (lift (pullback.snd (arrowEndpoint A 1) g)
    (SSet.const (vertex 1))) (lift_snd _ _)
  have hab : a ≫ familyOver g = b ≫ cylinderOver g := by
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, familyOver_base, cylinderOver_base]
      refine (ι₁_runcurry _).trans (pullback.condition.trans ?_)
      exact (lift_fst_assoc _ _ _).symm
    · rw [probeEquiv_precomp_label, probeEquiv_precomp_label, familyOver_label, cylinderOver_label,
        coloredMap_ι_assoc, coloredMap_ι_assoc]
      refine congrArg ((colored B).ι ≫ ·) ?_
      exact (lift_fst_assoc _ _ _).trans ((Category.id_comp _).trans (lift_fst _ _).symm)
  refine (congrArg Over.Hom.left hab).trans ?_
  rw [Over.comp_left, ← Category.assoc]
  refine congrArg (· ≫ (cylinderOver g).left) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (lift_fst _ _).trans (by rw [Category.assoc, lift_fst, Category.comp_id])
  · exact (lift_snd _ _).trans (by rw [Category.assoc, lift_snd, SSet.comp_const])

private def isInitialColored (K : SSet.{u}) :
    IsInitial (colored (Over.mk (SSet.const (vertex 0) : K ⟶ Δ[1])) : SSet.{u}) :=
  (colored_zero K).symm ▸ SSet.Subcomplex.isInitialBot (X := K)

private theorem sourceOver_ext {a b : Over.mk (SSet.const (vertex 0) : K ⟶ Δ[1]) ⟶ totalOver g}
    (h : (probeEquiv g _ a).base = (probeEquiv g _ b).base) : a = b :=
  probeEquiv_ext g h ((isInitialColored K).hom_ext _ _)

/-- The inclusion of the target category over the vertex `0`. -/
private def sourceOver : Over.mk (SSet.const (vertex 0) : A ⟶ Δ[1]) ⟶ totalOver g :=
  (probeEquiv g _).symm
    { base := 𝟙 A
      label := (isInitialColored A).to _
      comm := (isInitialColored A).hom_ext _ _ }

private theorem sourceOver_base : (probeEquiv g _ (sourceOver g)).base = 𝟙 A :=
  congrArg Probe.base (Equiv.apply_symm_apply _ _)

/-- The fiber at `0` of the correspondence of a functor is its target category, and the section of
an arrow has the source of the arrow as its value at `0`. -/
theorem exists_iso_arrowSections_evaluation_zero :
    ∃ e : A ≅ correspondenceFiber (totalOver g).hom 0,
      arrowSections g ≫ correspondenceEvaluation _ 0 = arrowTargetPullbackSource g ≫ e.hom := by
  let q := (totalOver g).hom
  let ov {K : SSet.{u}} (f : K ⟶ correspondenceFiber q 0) :
      Over.mk (SSet.const (vertex 0) : K ⟶ Δ[1]) ⟶ totalOver g :=
    Over.homMk (f ≫ pullback.fst _ _) (by
      rw [Category.assoc]
      exact (congrArg (f ≫ ·) pullback.condition).trans
        ((congrArg (f ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)))
  have hov {K K' : SSet.{u}} (a : K' ⟶ K) (f : K ⟶ correspondenceFiber q 0) :
      (probeEquiv g _ (ov (a ≫ f))).base = a ≫ (probeEquiv g _ (ov f)).base := by
    let a' : Over.mk (SSet.const (vertex 0) : K' ⟶ Δ[1]) ⟶ Over.mk (SSet.const (vertex 0)) :=
      Over.homMk a (SSet.comp_const _ _)
    have h : ov (a ≫ f) = a' ≫ ov f := Over.OverMorphism.ext (Category.assoc _ _ _)
    rw [h, probeEquiv_precomp_base]
    rfl
  have hinj {K : SSet.{u}} {a b : K ⟶ correspondenceFiber q 0}
      (h : (probeEquiv g _ (ov a)).base = (probeEquiv g _ (ov b)).base) : a = b :=
    pullback.hom_ext (congrArg Over.Hom.left (sourceOver_ext g h))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let t := sourceOver g
  let s : A ⟶ correspondenceFiber q 0 :=
    pullback.lift t.left (SSet.stdSimplex.isTerminalObj₀.from A)
      ((Over.w t).trans (SSet.comp_const _ _).symm)
  have hs : (probeEquiv g _ (ov s)).base = 𝟙 A := by
    have : ov s = t := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    rw [this]
    exact sourceOver_base g
  let r : correspondenceFiber q 0 ⟶ A := (probeEquiv g _ (ov (𝟙 _))).base
  have hr {K : SSet.{u}} (f : K ⟶ correspondenceFiber q 0) :
      (probeEquiv g _ (ov f)).base = f ≫ r := by
    rw [← hov, Category.comp_id]
  refine ⟨⟨s, r, (hr s).symm.trans hs, hinj ?_⟩, hinj ?_⟩
  · rw [hov, hs, Category.comp_id]
  · refine Eq.trans ?_ ((hov _ s).trans ((congrArg _ hs).trans (Category.comp_id _))).symm
    let Y := arrowTargetPullback g
    let a : Over.mk (SSet.const (vertex 0) : Y ⟶ Δ[1]) ⟶ prism Y :=
      Over.homMk (lift (𝟙 Y) (SSet.const (vertex 0))) (lift_snd _ _)
    have : ov (arrowSections g ≫ correspondenceEvaluation q 0) = a ≫ familyOver g := by
      apply Over.OverMorphism.ext
      refine (Category.assoc _ _ _).trans ?_
      rw [comp_correspondenceEvaluation_fst, sectionsCylinder_arrowSections]
      rfl
    rw [this, probeEquiv_precomp_base, familyOver_base]
    exact ι₀_runcurry _

/-- The arrow of an object of the pullback. -/
private abbrev arrowAt (y : (arrowTargetPullback g) _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ A :=
  (SSet.functionSpaceVertexEquiv _ A).symm ((pullback.fst (arrowEndpoint A 1) g).app (op ⦋0⦌) y)

private def edgeOver (y : (arrowTargetPullback g) _⦋0⦌) :
    Over.mk (𝟙 (Δ[1] : SSet.{u})) ⟶ totalOver g :=
  (Over.homMk (intervalEdge y) (lift_snd _ _) : Over.mk (𝟙 _) ⟶ prism _) ≫ familyOver g

private theorem edgeOver_base (y : (arrowTargetPullback g) _⦋0⦌) :
    (probeEquiv g _ (edgeOver g y)).base = arrowAt g y := by
  rw [edgeOver, probeEquiv_precomp_base, familyOver_base, arrowAt]
  exact (rcurry_app _ y).symm.trans (by rw [rcurry_runcurry])

private theorem edgeOver_label (y : (arrowTargetPullback g) _⦋0⦌) :
    (probeEquiv g _ (edgeOver g y)).label = (colored (Over.mk (𝟙 (Δ[1] : SSet.{u})))).ι ≫
      SSet.const ((pullback.snd (arrowEndpoint A 1) g).app (op ⦋0⦌) y) := by
  rw [edgeOver, probeEquiv_precomp_label, familyOver_label, coloredMap_ι_assoc]
  refine congrArg ((colored _).ι ≫ ·) ?_
  exact (lift_fst_assoc _ _ _).trans (SSet.const_comp _ _)

private theorem ι_σ_one : (colored (Over.mk (SSet.stdSimplex.σ (0 : Fin 2) :
      (Δ[2] : SSet.{u}) ⟶ Δ[1]))).ι ≫ SSet.stdSimplex.σ (1 : Fin 2) = SSet.const (vertex 1) := by
  apply NatTrans.ext
  funext ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨x : (Δ[2] : SSet.{u}) _⦋n⦌, hx⟩
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have h := (SSet.stdSimplex.mem_face_iff _ _).1 hx i
  change Fin.predAbove 0 (x i) ∈ ({1} : Finset (Fin 2)) at h
  change Fin.predAbove 1 (x i) = 1
  generalize x i = j at h ⊢
  revert h
  revert j
  decide

private theorem δ_zero_σ_one : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
    (SSet.const (vertex 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
  refine stdSimplex_hom_ext_on_vertices fun v => ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i <;> rfl

private theorem δ_one_σ_one : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
    𝟙 (Δ[1] : SSet.{u}) := by
  refine stdSimplex_hom_ext_on_vertices fun v => ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i <;> rfl

private theorem δ_two_σ_one : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
    𝟙 (Δ[1] : SSet.{u}) := by
  refine stdSimplex_hom_ext_on_vertices fun v => ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i <;> rfl

private theorem δ_two_σ_zero : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) =
    (SSet.const (vertex 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
  refine stdSimplex_hom_ext_on_vertices fun v => ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i <;> rfl

private theorem isCartesianEdge_iff_of_isEquivalenceEdge {X S : SSet.{u}} [S.Quasicategory]
    (q : X ⟶ S) [SSet.InnerFibration q] {a : (Δ[1] : SSet.{u}) ⟶ X}
    (h : IsEquivalenceEdge (a ≫ q)) :
    IsCartesianEdge q a ↔ IsEquivalenceEdge a := by
  have := SSet.quasicategory_of_innerFibration q
  have h₁ := isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map q
    (SSet.Edge.mk' (SSet.yonedaEquiv a))
  have h₂ : IsEquivalenceEdge a ↔
      IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv a))) := Iff.rfl
  have h₃ : IsEquivalenceEdge (a ≫ q) ↔ _ :=
    Quasicategories.Represents.isEquivalenceEdge_iff
      ⟨(SSet.Edge.mk' (SSet.yonedaEquiv a)).map q, (Equiv.symm_apply_eq _).2 (by
        rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]), rfl⟩
  rw [h₂, h₁, ← h₃, and_iff_left h]
  exact iff_of_eq (congrArg (IsCartesianEdge _) (Equiv.symm_apply_apply _ _).symm)

private theorem exists_triangle {α : (Δ[1] : SSet.{u}) ⟶ A} {d : D _⦋0⦌}
    (hα : SSet.const (vertex 1) ≫ α = (SSet.const (g.app (op ⦋0⦌) d) : (Δ[1] : SSet.{u}) ⟶ A)) :
    ∃ t : Over.mk (SSet.stdSimplex.σ (0 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]) ⟶ totalOver g,
      (probeEquiv g _ t).base = SSet.stdSimplex.σ (1 : Fin 2) ≫ α ∧
      (probeEquiv g _ t).label = (colored _).ι ≫ SSet.const d := by
  have h : (colored (Over.mk (SSet.stdSimplex.σ (0 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]))).ι ≫
      SSet.stdSimplex.σ (1 : Fin 2) ≫ α = ((colored _).ι ≫ SSet.const d) ≫ g := by
    have hα' : ∀ {K : SSet.{u}}, (SSet.const (vertex 1) : K ⟶ _) ≫ α =
        SSet.const (g.app (op ⦋0⦌) d) := fun {K} => by
      rw [← SSet.comp_const (SSet.const (vertex 0) : K ⟶ (Δ[1] : SSet.{u})), Category.assoc, hα,
        SSet.comp_const]
    rw [← Category.assoc, ι_σ_one, hα', SSet.comp_const, SSet.const_comp]
  exact ⟨(probeEquiv g _).symm ⟨_, _, h⟩, congrArg Probe.base (Equiv.apply_symm_apply _ _),
    congrArg Probe.label (Equiv.apply_symm_apply _ _)⟩

variable [A.Quasicategory] [D.Quasicategory]

/-- An edge over the interval in the correspondence is Cartesian if and only if its arrow in the
target category is an equivalence. -/
private theorem isCartesianEdge_left_iff (E : Over.mk (𝟙 (Δ[1] : SSet.{u})) ⟶ totalOver g)
    {d : D _⦋0⦌} (hd : (probeEquiv g _ E).label = (colored _).ι ≫ SSet.const d) :
    IsCartesianEdge (totalOver g).hom E.left ↔ IsEquivalenceEdge (probeEquiv g _ E).base := by
  have := innerFibration_totalOver g
  have : (totalOver g).left.Quasicategory := SSet.quasicategory_of_innerFibration (totalOver g).hom
  generalize hα' : (probeEquiv g _ E).base = α
  have hα : SSet.const (vertex 1) ≫ α =
      (SSet.const (g.app (op ⦋0⦌) d) : (Δ[1] : SSet.{u}) ⟶ A) := by
    have h := (probeEquiv g _ E).comm
    rw [hα', hd, Category.assoc, SSet.const_comp] at h
    have := congrArg (coloredLift (B := Over.mk (𝟙 (Δ[1] : SSet.{u})))
      (SSet.const (vertex 1) : (Δ[1] : SSet.{u}) ⟶ _) (Category.comp_id _) ≫ ·) h
    simp only [← Category.assoc, coloredLift_ι] at this
    exact this.trans (SSet.comp_const _ _)
  let B : Over (Δ[1] : SSet.{u}) := Over.mk (SSet.stdSimplex.σ (0 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ _)
  obtain ⟨t, ht₁, ht₂⟩ : ∃ t : B ⟶ totalOver g,
      (probeEquiv g B t).base = SSet.stdSimplex.σ (1 : Fin 2) ≫ α ∧
      (probeEquiv g B t).label = (colored B).ι ≫ SSet.const d := exists_triangle g hα
  have h₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫ t.left = (crossEdgeOver g d).left := by
    let a : Over.mk (𝟙 (Δ[1] : SSet.{u})) ⟶ B :=
      Over.homMk (SSet.stdSimplex.δ 0) stdSimplex_δ_zero_comp_σ_zero
    suffices h : a ≫ t = crossEdgeOver g d from congrArg Over.Hom.left h
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, ht₁, crossEdgeOver_base, ← hα, ← δ_zero_σ_one, Category.assoc]
      rfl
    · rw [probeEquiv_precomp_label, ht₂, crossEdgeOver_label, coloredMap_ι_assoc, SSet.comp_const]
  have h₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ t.left = E.left := by
    let a : Over.mk (𝟙 (Δ[1] : SSet.{u})) ⟶ B :=
      Over.homMk (SSet.stdSimplex.δ 1) stdSimplex_δ_one_comp_σ_zero
    suffices h : a ≫ t = E from congrArg Over.Hom.left h
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, ht₁, hα']
      change SSet.stdSimplex.δ 1 ≫ _ ≫ α = α
      rw [← Category.assoc, δ_one_σ_one, Category.id_comp]
    · rw [probeEquiv_precomp_label, ht₂, hd, coloredMap_ι_assoc, SSet.comp_const]
  have h₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ t.left = α ≫ (sourceOver g).left := by
    let a : Over.mk (SSet.const (vertex 0) : (Δ[1] : SSet.{u}) ⟶ _) ⟶ B :=
      Over.homMk (SSet.stdSimplex.δ 2) δ_two_σ_zero
    let b : Over.mk (SSet.const (vertex 0) : (Δ[1] : SSet.{u}) ⟶ _) ⟶
        Over.mk (SSet.const (vertex 0) : A ⟶ Δ[1]) := Over.homMk α (SSet.comp_const _ _)
    suffices h : a ≫ t = b ≫ sourceOver g from congrArg Over.Hom.left h
    apply sourceOver_ext g
    rw [probeEquiv_precomp_base, ht₁, probeEquiv_precomp_base, sourceOver_base]
    change SSet.stdSimplex.δ 2 ≫ _ ≫ α = α ≫ _
    rw [← Category.assoc, δ_two_σ_one, Category.id_comp, Category.comp_id]
  have := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (totalOver g).hom t.left (by
    rw [h₀]
    exact crossEdgeOver_isCartesian g d)
  rw [h₁, h₂] at this
  refine this.symm.trans ((isCartesianEdge_iff_of_isEquivalenceEdge _ ?_).trans
    ⟨fun h => ?_, fun h => IsEquivalenceEdge.comp_functor h _⟩)
  · rw [Category.assoc, Over.w]
    exact (congrArg IsEquivalenceEdge (SSet.comp_const (Z := (Δ[1] : SSet.{u})) α
      (vertex 0))).mpr (isEquivalenceEdge_const _)
  · let r := (probeEquiv g (Over.mk (totalOver g).hom) (𝟙 _)).base
    have hr : (sourceOver g).left ≫ r = 𝟙 A := by
      refine Eq.trans ?_ (sourceOver_base g)
      exact (probeEquiv_precomp_base g (B := Over.mk (totalOver g).hom) (sourceOver g)
        (𝟙 _)).symm.trans (congrArg (fun s => (probeEquiv g _ s).base) (Category.comp_id _))
    have := IsEquivalenceEdge.comp_functor h r
    rwa [Category.assoc, hr, Category.comp_id] at this

/-- The section of an arrow is a Cartesian edge if and only if the arrow is an equivalence. -/
theorem isCartesianEdge_arrowSections_iff (y : (arrowTargetPullback g) _⦋0⦌) :
    IsCartesianEdge (totalOver g).hom (sectionEdge _ ((arrowSections g).app (op ⦋0⦌) y)) ↔
      IsEquivalenceEdge ((SSet.functionSpaceVertexEquiv _ A).symm
        ((pullback.fst (arrowEndpoint A 1) g).app (op ⦋0⦌) y)) := by
  rw [sectionEdge_app, sectionsCylinder_arrowSections]
  exact (isCartesianEdge_left_iff g (edgeOver g y) (edgeOver_label g y)).trans
    (iff_of_eq (congrArg _ (edgeOver_base g y)))

omit [D.Quasicategory] in
/-- The correspondence of a functor `g` determines the functor `g` between its fibers, up to the
isomorphisms of the fibers with the two categories. -/
theorem exists_isAssociatedRight_totalOver :
    ∃ (e : A ≅ correspondenceFiber (totalOver g).hom 0)
      (e' : correspondenceFiber (totalOver g).hom 1 ≅ D),
      (strictSectionIntervalCorrespondence (totalOver g).hom).IsAssociatedRight
        (e'.hom ≫ g ≫ e.hom) := by
  let H : D ⊗ (Δ[1] : SSet.{u}) ⟶ (totalOver g).left := (cylinderOver g).left
  have hH : (associatedRightCylinder g).hom = H := associatedRightCylinder_hom g
  have h₀ : intervalFace D 0 ≫ H = g ≫ (sourceFiberIso g).hom ≫ pullback.fst _ _ :=
    (congrArg (intervalFace D 0 ≫ ·) hH).symm.trans (associatedRightCylinder g).atSource
  have h₁ : intervalFace D 1 ≫ H = (targetFiberIso g).hom ≫ pullback.fst _ _ :=
    (congrArg (intervalFace D 1 ≫ ·) hH).symm.trans (associatedRightCylinder g).atTarget
  have h (i : Fin 2) : intervalFace _ i ≫ (targetFiberIso g).inv ▷ (Δ[1] : SSet.{u}) ≫ H =
      (targetFiberIso g).inv ≫ intervalFace D i ≫ H := by
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    rw [intervalFace, intervalFace, lift_whiskerRight, comp_lift, SSet.comp_const,
      Category.id_comp, Category.comp_id]
  refine ⟨sourceFiberIso g, (targetFiberIso g).symm,
    ⟨(targetFiberIso g).inv ▷ (Δ[1] : SSet.{u}) ≫ H, ?_, (h 0).trans ?_, (h 1).trans ?_⟩,
    fun y => ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Over.w (cylinderOver g))).trans (whiskerRight_snd _ _))
  · rw [h₀]
    change _ = ((targetFiberIso g).inv ≫ g ≫ (sourceFiberIso g).hom) ≫ 𝟙 _ ≫ pullback.fst _ _
    rw [Category.id_comp, Category.assoc, Category.assoc]
  · rw [h₁]
    exact ((targetFiberIso g).inv_hom_id_assoc _).trans (Category.id_comp _).symm
  · have : intervalEdge y ≫ (targetFiberIso g).inv ▷ (Δ[1] : SSet.{u}) ≫ H =
        intervalEdge ((targetFiberIso g).inv.app (op ⦋0⦌) y) ≫ (associatedRightCylinder g).hom := by
      rw [← Category.assoc, SplitUniverseQuillen.intervalEdge_map]
      exact (congrArg (intervalEdge _ ≫ ·) hH).symm
    exact (congrArg (IsCartesianEdge (totalOver g).hom) this).mpr
      (associatedRightCylinder_edge_isCartesian g _)

end HigherAlgebra.Quasicategory
