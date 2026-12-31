module

public import HigherAlgebra.Presentable.StableEnvelope
import HigherAlgebra.Quasicategory.FiberwiseEquivalence
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence

/-!
# Stable envelopes and equivalences over the target

Let `u : Y ⟶ C` be a stable envelope of `C` and let `φ : X ⟶ Y` be an equivalence of ∞-categories.
If the composite `φ ≫ u` is a categorical fibration, then it is a stable envelope of `C`, too. The
same is true for the stable envelopes of a Cartesian fibration `p : C ⟶ D`.

The proof transports each condition along `φ`. For the stable envelopes of a fibration we use that
Cartesian fibrations and Cartesian edges are invariant under equivalences over the base, and that
`φ` induces an equivalence between the fibers over each vertex of `D`.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.CartesianIntervalCorrespondence (isCartesianEdge_iff_of_equivalence_over
  isCartesianFibration_iff_of_equivalence_over)
open HigherToposTheory.PresentableFibrations (IsPresentableFibration strictFiber
  isPresentableFibration_iff_of_categoricalEquivalences_over_of_cartesian)
open HigherToposTheory.PresheafToposCotensors (categoricalEquivalences_ihom_map
  exists_homotopyInverse)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (IsStableQuasicategory)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Presentable

section Adjoints

variable {X Y C : SSet.{v}} [X.Quasicategory] [Y.Quasicategory] [C.Quasicategory]

/-- Precomposition with an equivalence does not change whether a functor has a left adjoint. -/
private theorem exists_leftAdjoint_comp {φ : X ⟶ Y} (hφ : SSet.categoricalEquivalences φ)
    {g : Y ⟶ C} (h : ∃ L, IsQuasicategoryLeftAdjoint L g) :
    ∃ L, IsQuasicategoryLeftAdjoint L (φ ≫ g) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨ψ, -, hψ⟩ := exists_homotopyInverse hφ
  refine ⟨L ≫ ψ, hL.of_categoricalEquivalences (MorphismProperty.id_mem _ C) hφ ?_ ?_⟩
  · rw [Category.assoc, Category.id_comp]
    exact hψ.comp_left L
  · rw [Category.comp_id]
    exact AreHomotopic.refl _

/-- Composition with an equivalence does not change whether a functor has a left adjoint. -/
private theorem exists_leftAdjoint_comp_iff {φ : X ⟶ Y} (hφ : SSet.categoricalEquivalences φ)
    (g : C ⟶ X) : (∃ L, IsQuasicategoryLeftAdjoint L (g ≫ φ)) ↔
      ∃ L, IsQuasicategoryLeftAdjoint L g := by
  obtain ⟨ψ, hψ, hψ'⟩ := exists_homotopyInverse hφ
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨φ ≫ L, hL.of_categoricalEquivalences hφ (MorphismProperty.id_mem _ C) ?_ ?_⟩
    · rw [Category.comp_id]
      exact AreHomotopic.refl _
    · rw [Category.id_comp]
      exact AreHomotopic.refl _
  · rintro ⟨L, hL⟩
    have hψe : SSet.categoricalEquivalences ψ := (categoricalEquivalences_iff_exists_inverse ψ).2
      ⟨φ, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hψ',
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hψ⟩
    refine ⟨ψ ≫ L, hL.of_categoricalEquivalences hψe (MorphismProperty.id_mem _ C) ?_ ?_⟩
    · rw [Category.comp_id]
      exact AreHomotopic.refl _
    · rw [Category.assoc, Category.id_comp]
      simpa only [Category.comp_id] using hψ.comp_left g

end Adjoints

/-- An equivalence `φ : X ⟶ Y` induces an equivalence between the ∞-categories of functors with a
left adjoint from `E` to `X` and to `Y`. -/
private theorem exists_rightAdjointFunctors_map {E X Y : SSet.{u + 1}} [E.Quasicategory]
    [X.Quasicategory] [Y.Quasicategory] {φ : X ⟶ Y} (hφ : SSet.categoricalEquivalences φ) :
    ∃ ψ : (rightAdjointFunctors E X : SSet.{u + 1}) ⟶ (rightAdjointFunctors E Y : SSet.{u + 1}),
      ψ ≫ (rightAdjointFunctors E Y).ι = (rightAdjointFunctors E X).ι ≫ (ihom E).map φ ∧
        SSet.categoricalEquivalences ψ := by
  have : ((ihom E).obj X).Quasicategory := functorSimplicialSet_quasicategory E X
  have : ((ihom E).obj Y).Quasicategory := functorSimplicialSet_quasicategory E Y
  refine ⟨_, Subcomplex.lift_ι _ _,
    CompactlyGeneratedLocalization.categoricalEquivalences_fullSubcategory_of_iff
      (fun F ↦ ∃ L : X ⟶ E, IsQuasicategoryLeftAdjoint L
        ((functionSpaceVertexEquiv E X).symm (HomotopyCategory.objEquiv F)))
      (fun F ↦ ∃ L : Y ⟶ E, IsQuasicategoryLeftAdjoint L
        ((functionSpaceVertexEquiv E Y).symm (HomotopyCategory.objEquiv F)))
      ((ihom E).map φ) (categoricalEquivalences_ihom_map hφ) (fun x ↦ ?_) fun {x y} hxy ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv E X).surjective x
    rw [functionSpaceVertexEquiv_post]
    change (∃ L, IsQuasicategoryLeftAdjoint L ((functionSpaceVertexEquiv E X).symm
      (functionSpaceVertexEquiv E X g))) ↔ ∃ L, IsQuasicategoryLeftAdjoint L
        ((functionSpaceVertexEquiv E Y).symm (functionSpaceVertexEquiv E Y (g ≫ φ)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (exists_leftAdjoint_comp_iff hφ g).symm
  · obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv E Y).surjective x
    obtain ⟨g', rfl⟩ := (functionSpaceVertexEquiv E Y).surjective y
    change (∃ L, IsQuasicategoryLeftAdjoint L ((functionSpaceVertexEquiv E Y).symm
      (functionSpaceVertexEquiv E Y g))) ↔ ∃ L, IsQuasicategoryLeftAdjoint L
        ((functionSpaceVertexEquiv E Y).symm (functionSpaceVertexEquiv E Y g'))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact exists_congr
      ((areHomotopic_iff_nonempty_iso g g').2 hxy).isQuasicategoryLeftAdjoint_iff_right

/-- Let `u : Y ⟶ C` be a stable envelope of `C` and let `φ : X ⟶ Y` be an equivalence. If `φ ≫ u`
is a categorical fibration, then it is a stable envelope of `C`. -/
theorem IsStableEnvelope.comp_of_categoricalEquivalences {X Y C : SSet.{u + 1}} [X.Quasicategory]
    [Y.Quasicategory] [C.Quasicategory] {u : Y ⟶ C} (hu : IsStableEnvelope C u) {φ : X ⟶ Y}
    (hφ : SSet.categoricalEquivalences φ) (h : IsCategoricalFibration (φ ≫ u)) :
    IsStableEnvelope C (φ ≫ u) := by
  obtain ⟨-, hs, hp, ha, huniv⟩ := hu
  refine ⟨h, ?_, (isPresentableQuasicategory_iff_of_categoricalEquivalences hφ).2 hp,
    exists_leftAdjoint_comp hφ ha, fun E _ hE hEs ↦ ?_⟩
  · rw [← Stable.isStable_iff_isStableQuasicategory] at hs ⊢
    exact (Stable.isStable_iff_of_categoricalEquivalences hφ).2 hs
  · obtain ⟨θ, hθ, hθe⟩ := huniv E hE hEs
    obtain ⟨ψ, hψ, hψe⟩ := exists_rightAdjointFunctors_map (E := E) hφ
    refine ⟨ψ ≫ θ, ?_, MorphismProperty.comp_mem _ _ _ hψe hθe⟩
    rw [Category.assoc, hθ, reassoc_of% hψ, Functor.map_comp]

/-- Let `u : Y ⟶ C` be a stable envelope of a Cartesian fibration `p : C ⟶ D` and let `φ : X ⟶ Y`
be an equivalence. If `φ ≫ u` is a categorical fibration, then it is a stable envelope of `p`. -/
theorem IsStableEnvelopeOfFibration.comp_of_categoricalEquivalences {X Y C D : SSet.{u + 1}}
    [D.Quasicategory] {p : C ⟶ D} (hp : IsCartesianFibration p) {u : Y ⟶ C}
    (hu : IsStableEnvelopeOfFibration p u) {φ : X ⟶ Y} (hφ : SSet.categoricalEquivalences φ)
    (h : IsCategoricalFibration (φ ≫ u)) : IsStableEnvelopeOfFibration p (φ ≫ u) := by
  obtain ⟨-, hup, hc, hf⟩ := hu
  have hp' := IsCartesianFibration.categoricalFibrations hp
  have hq := IsCartesianFibration.categoricalFibrations hup.isCartesian
  have hr : categoricalFibrations (φ ≫ u ≫ p) := by
    rw [← Category.assoc]
    exact categoricalFibrations.comp_mem _ _
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 h) hp'
  have hrc : IsCartesianFibration (φ ≫ u ≫ p) :=
    (isCartesianFibration_iff_of_equivalence_over φ (u ≫ p) hq hr hφ).2 hup.isCartesian
  have hrp : IsPresentableFibration.{u, u + 1} (φ ≫ u ≫ p) :=
    (isPresentableFibration_iff_of_categoricalEquivalences_over_of_cartesian hrc hup.isCartesian
      rfl hφ).2 hup
  have key {q : X ⟶ D} (w : (φ ≫ u) ≫ p = q) (hq : IsPresentableFibration.{u, u + 1} q)
      (hc : ∀ e, IsCartesianEdge q e → IsCartesianEdge p (e ≫ φ ≫ u))
      (hf : ∀ d, IsStableEnvelope (strictFiber p d) (baseChangeMap w (SSet.const d))) :
      IsStableEnvelopeOfFibration p (φ ≫ u) := by
    subst w
    exact ⟨h, hq, hc, hf⟩
  refine key (Category.assoc _ _ _) hrp (fun e he ↦ ?_) fun d ↦ ?_
  · rw [← Category.assoc]
    exact hc _ ((isCartesianEdge_iff_of_equivalence_over φ (u ≫ p) hq hr hφ e).1 he)
  · have := hp.innerFibration
    have := quasicategory_of_innerFibration
      (pullback.snd p (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ D))
    have := hup.fiberQuasicategory d
    have := hrp.fiberQuasicategory d
    let a : strictFiber (φ ≫ u ≫ p) d ⟶ strictFiber (u ≫ p) d := baseChangeMap rfl (SSet.const d)
    let b : strictFiber (u ≫ p) d ⟶ strictFiber p d := baseChangeMap rfl (SSet.const d)
    have hab : baseChangeMap (Category.assoc φ u p) (SSet.const d) = a ≫ b := by
      apply pullback.hom_ext <;> simp [a, b]
    have ha : SSet.categoricalEquivalences a :=
      Quasicategory.categoricalEquivalences_of_isPullback
        ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 hr)
        ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 hq) rfl hφ
        (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
        (baseChangeMap_snd _ _) (baseChangeMap_fst _ _)
    have hab' : IsCategoricalFibration (a ≫ b) := by
      rw [← hab, SimplicialMap.isCategoricalFibration_iff_categoricalFibrations]
      exact categoricalFibrations.of_isPullback (isPullback_baseChangeMap _ _)
        ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 h)
    rw [hab]
    exact (hf d).comp_of_categoricalEquivalences ha hab'

end HigherAlgebra.Presentable
