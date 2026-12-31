module

public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherAlgebra.Stable.ExactFunctor
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Excision.Interchange
import HigherAlgebra.Spectra.ExcisiveUniversal
import HigherAlgebra.Spectra.PointwiseExactness
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Spectra.StabilityEvaluation
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.ProductFiniteLimits

/-!
# Full faithfulness criterion for exact functors into spectrum objects

[Higher Algebra, Lemma 1.4.4.8](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=158).
Let `C` be a stable quasicategory, `D` a quasicategory with finite limits, and `G : C ⟶ Sp(D)` an
exact functor. If the composite `g : C ⟶ D` of `G` with `Ω^∞` is fully faithful, then `G` is fully
faithful.

Limits of spectrum objects are computed at each pointed finite space, so `g` preserves finite
limits. Composition with `g` therefore defines a functor `j : Sp(C) ⟶ Sp(D)`. It is fully faithful
because `g` is, and it preserves finite limits. The functor `Ω^∞ : Sp(C) ⟶ C` followed by `G` also
preserves finite limits, and it has the same composite with `Ω^∞ : Sp(D) ⟶ D` as `j`. By the
universal property of spectrum objects the two functors are homotopic. Since `C` is stable,
`Ω^∞ : Sp(C) ⟶ C` is a categorical equivalence, so `G` is fully faithful.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsFinal IsStableQuasicategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

variable {D E : SSet.{u + 1}} [D.Quasicategory] [E.Quasicategory]

/-- The inclusion of the spectrum objects into the functor category is fully faithful. -/
private theorem isFullyFaithful_spectrumObjects_ι (D : SSet.{u + 1}) [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (spectrumObjects D).ι := by
  let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
  have h : spectrumObjects D = fullSubcategory ((ihom P).obj D) fun X ↦
      IsExcisive ((functionSpaceVertexEquiv P D).symm (HomotopyCategory.objEquiv X)) ∧
        IsReduced ((functionSpaceVertexEquiv P D).symm (HomotopyCategory.objEquiv X)) := by
    ext n x
    exact forall_and.symm
  rw [h]
  exact isFullyFaithful_fullSubcategory_ι _

/-- Limits of spectrum objects are computed at each pointed finite space. -/
private theorem isLimitDiagram_spectrumObjects_iff {K : SSet.{u + 1}}
    (hD : ∀ p : K ⟶ D, ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q)
    (q : simplicialLeftCone K ⟶ (spectrumObjects D : SSet.{u + 1})) :
    IsLimitDiagram q ↔
      ∀ x, IsLimitDiagram (q ≫ (spectrumObjects D).ι ≫ evalAtVertex x D) := by
  refine (isLimitDiagram_iff_comp_reducedExcisiveFunctors_ι hD q).trans ?_
  exact isLimitDiagram_functor_iff (q ≫ (spectrumObjects D).ι) fun _ ↦ hD _

/-- Two reduced excisive functors from a stable quasicategory to spectrum objects are homotopic if
they have the same composite with `Ω^∞`. -/
private theorem areHomotopic_of_comp_omegaInfinity_eq (hE : IsStable E)
    (ht : ∃ t, IsFinal D t) (hp : AdmitsPullbacks D)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    {a b : E ⟶ (spectrumObjects D : SSet.{u + 1})} (ha : IsReduced a ∧ IsExcisive a)
    (hb : IsReduced b ∧ IsExcisive b) (h : a ≫ omegaInfinity D z = b ≫ omegaInfinity D z) :
    AreHomotopic a b := by
  have := quasicategory_spectrumObjects D
  have := quasicategory_reducedExcisiveFunctors E D
  have := quasicategory_reducedExcisiveFunctors E (spectrumObjects D : SSet.{u + 1})
  obtain ⟨θ, hθ, hθe⟩ := exists_categoricalEquivalence_reducedExcisive_spectrumObjects hE.1
    (isStable_iff_admitsPullbacks_and_admitsPushouts.1 hE).2.2.1 ht hp z.2
  let v (f : E ⟶ (spectrumObjects D : SSet.{u + 1})) (hf : IsReduced f ∧ IsExcisive f) :
      (reducedExcisiveFunctors E (spectrumObjects D : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ f,
      (mem_fullSubcategory_obj_zero _ _).2
        ((congrArg IsExcisive (Equiv.symm_apply_apply _ f)).mpr hf.2),
      (mem_fullSubcategory_obj_zero _ _).2
        ((congrArg IsReduced (Equiv.symm_apply_apply _ f)).mpr hf.1)⟩
  have hv (f hf) : (θ.app (op ⦋0⦌) (v f hf)).1 =
      functionSpaceVertexEquiv E D (f ≫ omegaInfinity D z) :=
    (congrArg (fun k ↦ k.app (op ⦋0⦌) (v f hf)) hθ).trans (functionSpaceVertexEquiv_post _ _)
  have e : θ.app (op ⦋0⦌) (v a ha) = θ.app (op ⦋0⦌) (v b hb) :=
    Subtype.ext ((hv a ha).trans ((congrArg _ h).trans (hv b hb).symm))
  have hc : AreHomotopic (SSet.const (X := Δ[0]) (v a ha)) (SSet.const (v b hb)) :=
    .of_comp_isFullyFaithful ((SimplicialMap.isGeometricEquivalence_iff θ).1 hθe).1 (by
      rw [SSet.const_comp, SSet.const_comp, e]
      exact .refl _)
  exact (areHomotopic_iff_nonempty_iso a b).2
    ((hc.comp_right (Subcomplex.ι _)).nonempty_vertex_iso (stdSimplex.obj₀Equiv.symm 0))

/-- Let `G` be an exact functor from a stable quasicategory to the spectrum objects of a
quasicategory with finite limits. If the composite of `G` with `Ω^∞` is fully faithful, then `G` is
fully faithful. -/
theorem fullyFaithful_of_comp_omegaInfinity {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory]
    (hC : IsStableQuasicategory C)
    (hD : ∀ (J : SSet.{u + 1}) [J.Finite] (p : J ⟶ D), ∃ q : simplicialLeftCone J ⟶ D,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q)
    (s0 : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs0 : IsZeroSphere s0)
    (G : C ⟶ (spectrumObjects D : SSet.{u + 1})) (hG : IsExact G)
    (hg : SimplicialMap.IsFullyFaithful (G ≫ (spectrumObjects D).ι ≫ evalAtVertex s0 D)) :
    SimplicialMap.IsFullyFaithful G := by
  let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
  have := quasicategory_spectrumObjects C
  have := quasicategory_spectrumObjects D
  have hCs : IsStable C := .of_isStableQuasicategory hC
  have := quasicategory_op (X := C)
  have hCl := (LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram C).1
    (isStable_op_iff.2 hCs).admitsFiniteColimits
  have ht : ∃ t, IsFinal D t := exists_isFinal_of_admitsFiniteColimits_op
    ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram D).2 hD)
  have hDs := isStable_spectrumObjects ht fun p ↦ hD _ p
  -- The functor `Ω^∞` of `C` is an equivalence.
  let Ω := omegaInfinity C ⟨s0, hs0⟩
  have hΩ : categoricalEquivalences Ω :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Ω).1
      ((isStableQuasicategory_iff_isCategoricalEquivalence_omegaInfinity C hCl ⟨s0, hs0⟩).1 hC)
  have hCs' : IsStable (spectrumObjects C : SSet.{u + 1}) :=
    (isStable_iff_of_categoricalEquivalences hΩ).2 hCs
  -- The composite `g` preserves finite limits.
  let g : C ⟶ D := G ≫ (spectrumObjects D).ι ≫ evalAtVertex s0 D
  have hgl : PreservesFiniteLimits g :=
    ((preservesFiniteLimits_iff_isExact hCs hDs).2 hG).comp fun K _ q hq ↦
      (isLimitDiagram_spectrumObjects_iff (hD K) q).1 hq s0
  -- Composition with `g` defines the functor `j`.
  have hr : Subcomplex.range ((spectrumObjects C).ι ≫ (ihom P).map g) ≤ spectrumObjects D := by
    refine (range_le_spectrumObjects_iff _).2 fun x ↦ ?_
    have hx := ((range_le_spectrumObjects_iff (spectrumObjects C).ι).1 (by simp) x).comp hgl
    convert hx using 1
    apply (functionSpaceVertexEquiv P D).injective
    rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  let j := Subcomplex.lift _ hr
  have hj : j ≫ (spectrumObjects D).ι = (spectrumObjects C).ι ≫ (ihom P).map g :=
    Subcomplex.lift_ι _ hr
  have hje (x) : j ≫ (spectrumObjects D).ι ≫ evalAtVertex x D =
      ((spectrumObjects C).ι ≫ evalAtVertex x C) ≫ g := by
    rw [reassoc_of% hj, ihom_map_comp_evalAtVertex, Category.assoc]
  have hjf : SimplicialMap.IsFullyFaithful j := by
    refine .of_comp (g := (spectrumObjects D).ι) ?_ (isFullyFaithful_spectrumObjects_ι D)
    rw [hj]
    exact (isFullyFaithful_spectrumObjects_ι C).comp
      (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map hg)
  have hjl : PreservesFiniteLimits j := fun K _ q hq ↦
    (isLimitDiagram_spectrumObjects_iff (hD K) _).2 fun x ↦ by
      have h := hgl K _ ((isLimitDiagram_spectrumObjects_iff (hCl K) q).1 hq x)
      exact (congrArg IsLimitDiagram ((Category.assoc q j _).trans
        ((congrArg (q ≫ ·) (hje x)).trans (Category.assoc q _ g).symm))).mpr h
  -- The functors `j` and `Ω ≫ G` agree after composition with `Ω^∞` of `D`.
  have hh : AreHomotopic j (Ω ≫ G) :=
    areHomotopic_of_comp_omegaInfinity_eq hCs' ht (fun p ↦ hD _ p) ⟨s0, hs0⟩
      ((reduced_excisive_iff_preservesFiniteLimits hCs').2 hjl)
      ((reduced_excisive_iff_isExact hCs' hDs).2
        ((IsExact.of_categoricalEquivalences hΩ).comp hG)) (hje s0)
  -- Compose with an inverse of `Ω`.
  obtain ⟨s, hs, hs'⟩ := (categoricalEquivalences_iff_exists_inverse Ω).1 hΩ
  have hsf : SimplicialMap.IsFullyFaithful s := ((SimplicialMap.isGeometricEquivalence_iff s).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences s).2
      ((categoricalEquivalences_iff_exists_inverse s).2 ⟨Ω, hs', hs⟩))).1
  refine (hsf.comp (hjf.of_areHomotopic hh)).of_areHomotopic ?_
  simpa using ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs').comp_right G

end HigherAlgebra.Spectra
