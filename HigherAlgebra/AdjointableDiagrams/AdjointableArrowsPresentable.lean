module

public import HigherAlgebra.AdjointableDiagrams.DiagramSubcategories
import HigherAlgebra.AdjointableDiagrams.AdjointableArrows
import HigherAlgebra.AdjointableDiagrams.CatInfinityArrows
import HigherAlgebra.Presentable.CatInfinityPresentable
import HigherAlgebra.SimplicialCategory.StrictArrowsComparison
import HigherAlgebra.AdjointableDiagrams.CocartesianSubcategory
import HigherAlgebra.Quasicategories.EdgeDeterminedSubcomplexes
import HigherAlgebra.MarkedSimplicialSet.MarkedEdgeExtension
import HigherAlgebra.Presentable.PresentablePullbacks
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import HigherToposTheory.Chapter6.SlicePresentability
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Presentability of the ∞-category of adjointable arrows

The arrows of `Cat∞` that have a left adjoint, together with the left adjointable squares, form a
presentable ∞-category, and its inclusion into `Fun(Δ¹, Cat∞)` has a left adjoint. To prove this, we
replace `Fun(Δ¹, Cat∞)` by the ∞-category of categorical fibrations and strictly commutative
squares. There the adjointable arrows are the preimage of the coCartesian fibrations over the
interval under the functor that sends an arrow to its Cartesian cylinder.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialCategory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.Quasicategories (LeftAdjointable RightAdjointable)
open LeanFormalizations.Quasicategories MonoidalCategory
open MonoidalClosed (curry uncurry)
open HigherAlgebra.Presentable HigherAlgebra.MarkedOver HigherAlgebra.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

attribute [local instance] quasicategory_coe

private theorem leftAdjoint_transfer {N X P A : SSet.{u}} [N.Quasicategory] [X.Quasicategory]
    [P.Quasicategory] [A.Quasicategory] {Θ : N ⟶ X} {e : P ⟶ A} {i : P ⟶ N} {j : A ⟶ X}
    (w : i ≫ Θ = e ≫ j) (hΘ : categoricalEquivalences Θ) (he : categoricalEquivalences e)
    (h : ∃ L, IsQuasicategoryLeftAdjoint L i) : ∃ L, IsQuasicategoryLeftAdjoint L j := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨Θ', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse Θ).1 hΘ
  obtain ⟨e', h₃, h₄⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  refine ⟨Θ' ≫ L ≫ e, hL.of_categoricalEquivalences
    ((categoricalEquivalences_iff_exists_inverse Θ').2 ⟨Θ, h₂, h₁⟩)
    ((categoricalEquivalences_iff_exists_inverse e').2 ⟨e, h₄, h₃⟩) ?_ ?_⟩
  · have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₃).comp_left (Θ' ≫ L)
    simpa only [Category.assoc, Category.comp_id] using h
  · have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁).comp_left (e' ≫ i)
    have h' := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₄).comp_right (j ≫ Θ')
    have w' : e' ≫ e ≫ j ≫ Θ' = e' ≫ i ≫ Θ ≫ Θ' := by
      rw [← Category.assoc e, ← w, Category.assoc]
    simp only [Category.assoc, Category.comp_id, Category.id_comp, w'] at h h'
    exact h'.symm.trans h

private theorem presentable_of_preimage {N X B₀ B₁ : SSet.{u + 1}} [N.Quasicategory]
    [X.Quasicategory] [B₀.Quasicategory] [B₁.Quasicategory] (Θ : N ⟶ X)
    (hΘ : categoricalEquivalences Θ) (A : X.Subcomplex) [(A : SSet.{u + 1}).Quasicategory]
    (hA : categoricalFibrations A.ι) (U : B₁ ⟶ B₀) [Mono U] (hU : categoricalFibrations U)
    (R : N ⟶ B₀) (h : A.preimage Θ = (Subcomplex.range U).preimage R)
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hB₀ : IsPresentableQuasicategory.{u, u + 1} B₀)
    (hB₁ : IsPresentableQuasicategory.{u, u + 1} B₁)
    (hU' : ∃ L, IsQuasicategoryLeftAdjoint L U) (hR : ∃ L, IsQuasicategoryLeftAdjoint L R) :
    IsPresentableQuasicategory.{u, u + 1} (A : SSet.{u + 1}) ∧
      ∃ L, IsQuasicategoryLeftAdjoint L A.ι := by
  let P := A.preimage Θ
  have hr : IsIso (Subcomplex.toRange U) := inferInstanceAs (IsIso (Subfunctor.toRange U))
  have sq : IsPullback (A.fromPreimage Θ) P.ι A.ι Θ := Subcomplex.isPullback_fromPreimage A Θ
  have sq' : IsPullback ((Subcomplex.range U).fromPreimage R ≫ inv (Subcomplex.toRange U))
      ((Subcomplex.range U).preimage R).ι U R :=
    (Subcomplex.isPullback_fromPreimage (Subcomplex.range U) R).of_iso (Iso.refl _)
      (asIso (Subcomplex.toRange U)).symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp)
  replace sq' : ∃ a, IsPullback a P.ι U R := by
    rw [show P = _ from h]
    exact ⟨_, sq'⟩
  obtain ⟨a, sq'⟩ := sq'
  have hAq := (categoricalFibrations_iff_quasicategoryIsofibrations A.ι).1 hA
  have : InnerFibration P.ι := (innerFibration_iff _).2 (MorphismProperty.of_isPullback sq
    ((innerFibration_iff _).1 ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges
      A.ι).1 hA).1))
  have hP : (P : SSet.{u + 1}).Quasicategory := quasicategory_of_innerFibration P.ι
  have he : categoricalEquivalences (A.fromPreimage Θ) :=
    categoricalEquivalences_of_pullbackMap (r := Θ) (p := 𝟙 X) (q := 𝟙 _) sq.flip
      (IsPullback.of_horiz_isIso (fst := 𝟙 _) (g := 𝟙 X)
        ⟨(Category.id_comp A.ι).trans (Category.comp_id _).symm⟩).flip
      hAq hAq rfl (by simp) hΘ (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _)
      sq.w.symm (Category.comp_id _)
  obtain ⟨h₁, -, h₂⟩ := isPresentableQuasicategory_and_rightAdjoints_of_isPullback sq' hU hB₁
    ((isPresentableQuasicategory_iff_of_categoricalEquivalences hΘ).2 hX) hB₀ hU' hR
  exact ⟨h₁.of_categoricalEquivalences he, leftAdjoint_transfer sq.w.symm hΘ he h₂⟩

/-- The adjointable arrows among the categorical fibrations are the preimage of the coCartesian
fibrations over the interval. -/
private theorem preimage_leftAdjointable :
    (admissibleArrows.{u} (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
        (fun _ _ _ _ _ _ _ _ β ↦ LeftAdjointable β)).preimage
          (FibrantArrow.toArrows catInfinitySimplicial.{u}) =
      (Subcomplex.range (simplicialNerveFunctor.map MarkedFibration.forgetCocartesian.{u})).preimage
        (simplicialNerveFunctor.map MarkedFibration.cylinderFunctor.{u}) := by
  let N := simplicialNerveFunctor.obj (FibrantArrow.category catInfinitySimplicial.{u})
  let U := simplicialNerveFunctor.map MarkedFibration.forgetCocartesian.{u}
  let R := simplicialNerveFunctor.map MarkedFibration.cylinderFunctor.{u}
  have key (s : N _⦋1⦌) :
      (catInfinity.EdgeSatisfies (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
          (SSet.ι₀ ≫ uncurry (SSet.yonedaEquiv.symm s ≫ FibrantArrow.toArrows _)) ∧
        catInfinity.EdgeSatisfies (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
          (SSet.ι₁ ≫ uncurry (SSet.yonedaEquiv.symm s ≫ FibrantArrow.toArrows _)) ∧
        ∃ (C D C' D' : SmallQuasicategory.{u}) (G : C.1 ⟶ D.1) (V : C.1 ⟶ C'.1) (W : D.1 ⟶ D'.1)
          (G' : C'.1 ⟶ D'.1) (β : functorHomotopyObj (G ≫ W) ≅ functorHomotopyObj (V ≫ G')),
          Represents (uncurry (SSet.yonedaEquiv.symm s ≫ FibrantArrow.toArrows _)) β ∧
            LeftAdjointable β) ↔ R.app _ s ∈ (Subcomplex.range U).obj _ := by
    obtain ⟨w, H⟩ := represents_toArrows s
    refine (H.condition_iff
      (E := fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
      (Q := fun _ _ _ _ _ _ _ _ β ↦ LeftAdjointable β)).trans
      (Iff.trans ⟨fun h ↦ h.2.2, fun h ↦ ⟨?_, ?_, h⟩⟩
        (MarkedFibration.map_cylinderFunctor_mem_range_iff s w).symm)
    · obtain ⟨F, -, η, -, hη, -⟩ := h
      exact ⟨F, (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩⟩
    · obtain ⟨-, F, -, η, -, hη, -⟩ := h
      exact ⟨F, (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩⟩
  have hedge {n : ℕ} (σ : N _⦋n⦌) (θ : ⦋1⦌ ⟶ ⦋n⦌) :
      SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map θ.op
        ((FibrantArrow.toArrows catInfinitySimplicial.{u}).app _ σ)) =
      SSet.yonedaEquiv.symm (N.map θ.op σ) ≫ FibrantArrow.toArrows _ := by
    rw [← NatTrans.naturality_apply, SSet.yonedaEquiv_symm_comp]
  have : InnerFibration U := MarkedFibration.innerFibration_nerve_restrict _ _
    const_mem_univ
  have : Mono U := MarkedFibration.mono_nerve_forgetCocartesian
  have := innerFibration_range_ι U
  ext ⟨⟨n⟩⟩ σ
  constructor
  · intro h
    refine isEdgeDeterminedSubcomplex_iff.1
      (isEdgeDeterminedSubcomplex_of_innerFibration (A := Subcomplex.range U)) n _ fun θ ↦ ?_
    rw [← NatTrans.naturality_apply]
    exact (key _).1 (hedge σ θ ▸ h θ)
  · intro h θ
    dsimp only
    rw [hedge σ θ]
    refine (key _).2 ?_
    rw [NatTrans.naturality_apply]
    exact (Subcomplex.range U).map θ.op h

/-- The arrows with a left adjoint and the left adjointable squares form a presentable ∞-category,
and its inclusion into `Fun(Δ¹, Cat∞)` has a left adjoint. -/
theorem isPresentableQuasicategory_leftAdjointableArrows :
    IsPresentableQuasicategory.{u, u + 1} (admissibleArrows.{u}
        (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
        (fun _ _ _ _ _ _ _ _ β ↦ LeftAdjointable β) : SSet.{u + 1}) ∧
      ∃ L, IsQuasicategoryLeftAdjoint L (admissibleArrows.{u}
        (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
        (fun _ _ _ _ _ _ _ _ β ↦ LeftAdjointable β)).ι := by
  obtain ⟨hA, hι⟩ := quasicategory_and_categoricalFibrations_leftAdjointableArrows.{u}
  have := MarkedFibration.quasicategory_nerve const_mem_degenerateEdges.{u}
  have := MarkedFibration.quasicategory_nerve const_mem_univ.{u}
  have : (simplicialNerveFunctor.obj
      (FibrantArrow.category catInfinitySimplicial.{u})).Quasicategory :=
    FibrantArrow.quasicategory_nerve catInfinity.kanComplex_hom
  have := MarkedFibration.mono_nerve_forgetCocartesian.{u}
  exact presentable_of_preimage _ categoricalEquivalences_toArrows_catInfinity _ hι
    (simplicialNerveFunctor.map MarkedFibration.forgetCocartesian.{u})
    MarkedFibration.categoricalFibrations_nerve_forgetCocartesian
    (simplicialNerveFunctor.map MarkedFibration.cylinderFunctor.{u}) preimage_leftAdjointable
    isPresentableQuasicategory_catInfinity.functorQuasicategory
    (MarkedFibration.isPresentableQuasicategory_nerve const_mem_degenerateEdges)
    (MarkedFibration.isPresentableQuasicategory_nerve const_mem_univ)
    (MarkedFibration.exists_isQuasicategoryLeftAdjoint_restrict _ _)
    MarkedFibration.exists_isQuasicategoryLeftAdjoint_cylinderFunctor

end HigherAlgebra.AdjointableDiagrams
