module

public import HigherAlgebra.AdjointableDiagrams.PresentablePullbacks
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.PresentableAdjointFunctor
import HigherToposTheory.Chapter5.PresentableJoyalPullbacks
import HigherToposTheory.Chapter5.PresentableProducts
import HigherToposTheory.Chapter6.ProductLimits

/-!
# Intersections of presentable subcategories

Let `A` be a subcategory of an ∞-category `C`, that is, a subcomplex, and let `R i : B ⟶ C` be a
small family of functors. The intersection of the preimages of `A` under the functors `R i` is the
strict pullback of the product of the inclusions of `A` along the functor from `B` to the product.
If everything is presentable, all `R i` are right adjoints, and the inclusion of `A` is a right
adjoint and a categorical fibration, then the intersection is presentable and its inclusion is a
right adjoint (`isPresentableQuasicategory_and_rightAdjoint_iInf_preimage`).

For the functor to the product we use that a functor from a presentable ∞-category to a small
product of presentable ∞-categories is a right adjoint if all its components are
(`exists_leftAdjoint_of_forall_comp_π`).
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open PresentableAdjointFunctor
  (exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

/-- A functor from a presentable ∞-category to a small product of presentable ∞-categories is a
right adjoint if all its components are right adjoints. -/
theorem exists_leftAdjoint_of_forall_comp_π {I : Type (u + 1)} [Small.{u} I] {B : SSet.{u + 1}}
    [B.Quasicategory] {C : I → SSet.{u + 1}} [∀ i, (C i).Quasicategory] [(∏ᶜ C).Quasicategory]
    (hB : IsPresentableQuasicategory.{u, u + 1} B)
    (hC : ∀ i, IsPresentableQuasicategory.{u, u + 1} (C i)) (G : B ⟶ ∏ᶜ C)
    (hG : ∀ i, ∃ F, IsQuasicategoryLeftAdjoint F (G ≫ Pi.π C i)) :
    ∃ F, IsQuasicategoryLeftAdjoint F G := by
  have h i :=
    (exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 1}
      (G ≫ Pi.π C i) hB (hC i)).1 (hG i)
  refine (exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 1}
    G hB (isPresentableQuasicategory_pi_of_small hC)).2
    ⟨(AccessibleProducts.isAccessibleFunctor_pi_iff hB.1 inferInstance G).2 fun i ↦ (h i).1, ?_⟩
  intro K _ c hc
  refine (isLimitDiagram_pi_iff inferInstance (c ≫ G)).2 fun i ↦ ?_
  exact (congrArg IsLimitDiagram (Category.assoc c G (Pi.π C i))).mpr ((h i).2 c hc)

/-- The projections of a small product of presentable ∞-categories are right adjoints. -/
theorem exists_leftAdjoint_π {I : Type (u + 1)} [Small.{u} I] {C : I → SSet.{u + 1}}
    [∀ i, (C i).Quasicategory] [(∏ᶜ C).Quasicategory]
    (hC : ∀ i, IsPresentableQuasicategory.{u, u + 1} (C i)) (i : I) :
    ∃ F, IsQuasicategoryLeftAdjoint F (Pi.π C i) :=
  (exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 1}
    _ (isPresentableQuasicategory_pi_of_small hC) (hC i)).2
    ⟨AccessibleProducts.isAccessibleFunctor_piProjection (fun i ↦ (hC i).1) i,
      fun c hc ↦ (isLimitDiagram_pi_iff inferInstance c).1 hc i⟩

/-- Let `R i : B ⟶ C` be a small family of right adjoints between presentable ∞-categories. Let `A`
be a subcategory of `C` that is presentable and whose inclusion is a right adjoint and a
categorical fibration. Then the objects and morphisms of `B` that are sent to `A` by all `R i` form
a presentable subcategory whose inclusion is a right adjoint. -/
theorem isPresentableQuasicategory_and_rightAdjoint_iInf_preimage {I : Type (u + 1)} [Small.{u} I]
    {B C : SSet.{u + 1}} [B.Quasicategory] [C.Quasicategory] (A : C.Subcomplex)
    [(A : SSet.{u + 1}).Quasicategory] (R : I → (B ⟶ C))
    (hB : IsPresentableQuasicategory.{u, u + 1} B) (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hA : IsPresentableQuasicategory.{u, u + 1} (A : SSet.{u + 1}))
    (hι : SSet.categoricalFibrations A.ι) (hAι : ∃ F, IsQuasicategoryLeftAdjoint F A.ι)
    (hR : ∀ i, ∃ F, IsQuasicategoryLeftAdjoint F (R i)) :
    ∃ _ : ((⨅ i, A.preimage (R i) : B.Subcomplex) : SSet.{u + 1}).Quasicategory,
      IsPresentableQuasicategory.{u, u + 1}
          ((⨅ i, A.preimage (R i) : B.Subcomplex) : SSet.{u + 1}) ∧
        ∃ F, IsQuasicategoryLeftAdjoint F (⨅ i, A.preimage (R i) : B.Subcomplex).ι := by
  let D : B.Subcomplex := ⨅ i, A.preimage (R i)
  have := quasicategory_pi_of_factors (C := fun _ : I ↦ C) fun _ ↦ inferInstance
  have := quasicategory_pi_of_factors (C := fun _ : I ↦ (A : SSet.{u + 1})) fun _ ↦ inferInstance
  let p : ∏ᶜ (fun _ : I ↦ (A : SSet.{u + 1})) ⟶ ∏ᶜ (fun _ : I ↦ C) := Limits.Pi.map fun _ ↦ A.ι
  have hp : SSet.categoricalFibrations p :=
    MorphismProperty.limMap _ fun _ ↦ hι
  have hle (i : I) : Subcomplex.range (D.ι ≫ R i) ≤ A := by
    rintro n _ ⟨x, rfl⟩
    have hx : x.1 ∈ (⨅ i, A.preimage (R i) : B.Subcomplex).obj n := x.2
    exact Set.mem_iInter.1 ((Subfunctor.iInf_obj _ _).le hx) i
  let a : (D : SSet.{u + 1}) ⟶ ∏ᶜ (fun _ : I ↦ (A : SSet.{u + 1})) :=
    Pi.lift fun i ↦ Subcomplex.lift (D.ι ≫ R i) (hle i)
  have sq : IsPullback a D.ι p (Pi.lift R) := by
    refine ⟨⟨Pi.hom_ext _ _ fun i ↦ by simp [a, p]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ Subcomplex.lift s.snd ?_) (fun s ↦ ?_) (fun s ↦ rfl) (fun s m _ hm ↦ ?_)⟩⟩
    · rintro n _ ⟨x, rfl⟩
      rw [Subfunctor.iInf_obj, Set.mem_iInter]
      intro i
      have h := s.condition =≫ Pi.π _ i
      simp only [p, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π] at h
      change (s.snd ≫ R i).app n x ∈ A.obj n
      rw [← h]
      exact ((s.fst ≫ Pi.π _ i).app n x).2
    · refine Pi.hom_ext _ _ fun i ↦ (cancel_mono A.ι).1 ?_
      have h := s.condition =≫ Pi.π _ i
      simp only [p, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π] at h
      simp only [a, Category.assoc, Pi.lift_comp_π, Subcomplex.lift_ι]
      exact h.symm
    · exact (cancel_mono D.ι).1 hm
  have hQ : (D : SSet.{u + 1}).Quasicategory :=
    quasicategory_of_isPullback_categoricalFibration sq hp
  have h := isPresentableQuasicategory_and_rightAdjoints_of_isPullback sq hp
    (isPresentableQuasicategory_pi_of_small fun _ ↦ hA) hB
    (isPresentableQuasicategory_pi_of_small fun _ ↦ hC)
    (exists_leftAdjoint_of_forall_comp_π (isPresentableQuasicategory_pi_of_small fun _ ↦ hA)
      (fun _ ↦ hC) _ fun i ↦ ?_)
    (exists_leftAdjoint_of_forall_comp_π hB (fun _ ↦ hC) _ fun i ↦ by simpa using hR i)
  · exact ⟨hQ, h.1, h.2.2⟩
  · obtain ⟨F, hF⟩ := hAι
    obtain ⟨E, hE⟩ := exists_leftAdjoint_π (C := fun _ : I ↦ (A : SSet.{u + 1})) (fun _ ↦ hA) i
    have h : p ≫ Pi.π _ i = Pi.π _ i ≫ A.ι := Limits.Pi.map_π _ i
    rw [h]
    exact ⟨_, isQuasicategoryLeftAdjoint_comp _ _ _ _ hF hE⟩

end HigherAlgebra.AdjointableDiagrams
