module

public import HigherAlgebra.Spectra.Defs
public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherAlgebra.Stable.ExactFunctor
public import HigherToposTheory.Chapter5.PresentableFibrations
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Excision.Evaluation
import HigherAlgebra.Excision.Interchange
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.FiniteSpaces.Smallness
import HigherAlgebra.Limits.SquareInvariance
import HigherAlgebra.Spectra.Presentable
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Functors to spectrum objects that are exact at each pointed finite space

Composition with a functor that preserves finite limits takes reduced functors to reduced functors
and excisive functors to excisive functors. So it takes spectrum objects to spectrum objects.

Let `C` be a presentable ∞-category. Limits of spectrum objects of `C` are computed at each
pointed finite space. Let `G` be a functor from a stable ∞-category to the spectrum objects of `C`.
If the values of `G` at each pointed finite space preserve finite limits, then `G` is exact.
Together with the criterion for left adjoints of exact functors to spectrum objects, this shows that
such a functor `G` between presentable ∞-categories has a left adjoint as soon as its composite with
the functor `Ω^∞` has one.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsFinal IsStableQuasicategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {A C D : SSet.{u}}

/-- A functor that preserves finite limits preserves final objects. -/
private theorem isFinal_app {G : C ⟶ D} (hG : PreservesFiniteLimits G) {x : C _⦋0⦌}
    (hx : IsFinal C x) : IsFinal D (G.app (op ⦋0⦌) x) := by
  have key {E : SSet.{u}} (y : E _⦋0⦌) :
      IsLimitDiagram (SSet.const (X := simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u})) y) ↔
        IsFinal E y := by
    have e := isLimitDiagram_iff_isFinal_of_isInitial (K := ⊥_ SSet.{u}) initialIsInitial
      (SSet.const y)
    rwa [SSet.comp_const, SSet.yonedaEquiv_const] at e
  have h := hG (⊥_ SSet.{u}) _ ((key x).2 hx)
  rwa [SSet.const_comp, key] at h

/-- The composite of a reduced functor and a functor that preserves finite limits is reduced. -/
theorem IsReduced.comp {F : A ⟶ C} (hF : IsReduced F) {G : C ⟶ D}
    (hG : PreservesFiniteLimits G) : IsReduced (F ≫ G) :=
  fun x hx ↦ isFinal_app hG (hF x hx)

/-- The composite of an excisive functor and a functor that preserves finite limits is excisive. -/
theorem IsExcisive.comp {F : A ⟶ C} (hF : IsExcisive F) {G : C ⟶ D}
    (hG : PreservesFiniteLimits G) : IsExcisive (F ≫ G) := by
  intro σ hσ
  have h := hG (Λ[2, 2] : SSet.{u}) _ (hF σ hσ)
  rwa [Category.assoc, Category.assoc] at h

/-- A functor that is equivalent to a reduced functor is reduced. -/
theorem IsReduced.of_areHomotopic [D.Quasicategory] {F G : A ⟶ D} (hF : IsReduced F)
    (h : AreHomotopic F G) : IsReduced G := by
  obtain ⟨i⟩ := h.nonempty_mapHomotopyCategory_iso
  exact fun x hx ↦ isFinal_of_nonempty_iso (hF x hx) ⟨i.app (HomotopyCategory.mk x)⟩

/-- A functor that is equivalent to an excisive functor is excisive. -/
theorem IsExcisive.of_areHomotopic [D.Quasicategory] {F G : A ⟶ D} (hF : IsExcisive F)
    (h : AreHomotopic F G) : IsExcisive G :=
  fun σ hσ ↦ (Limits.isPullbackSquare_iff_of_areHomotopic (h.comp_left σ)).1 (hF σ hσ)

/-- A map to the functor category has values in the reduced excisive functors if and only if its
vertices are reduced and excisive. -/
theorem range_le_reducedExcisiveFunctors_iff {K : SSet.{u}} (f : K ⟶ (ihom A).obj D) :
    Subcomplex.range f ≤ reducedExcisiveFunctors A D ↔ ∀ x : K _⦋0⦌,
      IsReduced ((functionSpaceVertexEquiv A D).symm (f.app (op ⦋0⦌) x)) ∧
        IsExcisive ((functionSpaceVertexEquiv A D).symm (f.app (op ⦋0⦌) x)) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ le_inf (range_le_fullSubcategory_of_vertices _ _ fun x ↦ (h x).2)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ (h x).1)⟩
  have hx := h (op ⦋0⦌) ⟨x, rfl⟩
  exact ⟨(mem_fullSubcategory_obj_zero _ _).1 hx.2, (mem_fullSubcategory_obj_zero _ _).1 hx.1⟩

end HigherAlgebra.Excision

namespace HigherAlgebra.Spectra

open HigherAlgebra.Excision

variable {C D : SSet.{u + 1}}

/-- Composition with a functor that preserves finite limits preserves spectrum objects. -/
theorem IsSpectrumObject.comp {F : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ C}
    (hF : IsSpectrumObject F) {G : C ⟶ D} (hG : PreservesFiniteLimits G) :
    IsSpectrumObject (F ≫ G) :=
  ⟨hF.1.comp hG, hF.2.comp hG⟩

/-- A functor that is equivalent to a spectrum object is a spectrum object. -/
theorem IsSpectrumObject.of_areHomotopic [D.Quasicategory]
    {F G : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ D} (hF : IsSpectrumObject F)
    (h : AreHomotopic F G) : IsSpectrumObject G :=
  ⟨hF.1.of_areHomotopic h, hF.2.of_areHomotopic h⟩

/-- A map to the functor category has values in the spectrum objects if and only if its vertices are
spectrum objects. -/
theorem range_le_spectrumObjects_iff {K : SSet.{u + 1}}
    (f : K ⟶ (ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj C) :
    Subcomplex.range f ≤ spectrumObjects C ↔ ∀ x : K _⦋0⦌,
      IsSpectrumObject ((functionSpaceVertexEquiv _ C).symm (f.app (op ⦋0⦌) x)) :=
  range_le_reducedExcisiveFunctors_iff f

variable [C.Quasicategory] [D.Quasicategory]

omit [C.Quasicategory] [D.Quasicategory] in
/-- A functor with a left adjoint preserves finite limits. -/
theorem preservesFiniteLimits_of_isQuasicategoryLeftAdjoint {L : C ⟶ D} {G : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint L G) : PreservesFiniteLimits G :=
  fun _ _ q hq ↦ h.isLimitDiagram_comp q hq

/-- A presentable ∞-category has all finite limits. -/
theorem exists_limitDiagram_of_finite (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {K : SSet.{u + 1}} [K.Finite] (d : K ⟶ C) :
    ∃ q : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q :=
  have : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  IsPresentableQuasicategory.exists_limitDiagram.{u, 0} hC d

/-- The spectrum objects of a presentable ∞-category form a presentable ∞-category. -/
theorem isPresentableQuasicategory_spectrumObjects (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsPresentableQuasicategory.{u, u + 1} (spectrumObjects C : SSet.{u + 1}) :=
  have := pointedFiniteSpaces_quasicategory.{u}
  (presentable_and_exists_leftAdjoint_eval_reducedExcisiveFunctors
    isEssentiallySmallQuasicategory_pointedFiniteSpaces hC).1

/-- The evaluation of the spectrum objects of a presentable ∞-category at a pointed finite space has
a left adjoint. -/
theorem exists_leftAdjoint_ι_evalAtVertex (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ L : C ⟶ (spectrumObjects C : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L ((spectrumObjects C).ι ≫ evalAtVertex x C) :=
  have := pointedFiniteSpaces_quasicategory.{u}
  (presentable_and_exists_leftAdjoint_eval_reducedExcisiveFunctors
    isEssentiallySmallQuasicategory_pointedFiniteSpaces hC).2 x

/-- The spectrum objects of a presentable ∞-category form a stable ∞-category. -/
theorem isStable_spectrumObjects_of_isPresentable (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsStable (spectrumObjects C : SSet.{u + 1}) :=
  isStable_spectrumObjects (IsPresentableQuasicategory.exists_final.{u, 0} hC)
    fun p ↦ exists_limitDiagram_of_finite hC p

/-- A functor from a stable ∞-category to the spectrum objects of a presentable ∞-category is exact
if its value at each pointed finite space preserves finite limits. -/
theorem isExact_of_forall_evalAtVertex (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hD : IsStable D) (G : D ⟶ (spectrumObjects C : SSet.{u + 1}))
    (hG : ∀ x, PreservesFiniteLimits (G ≫ (spectrumObjects C).ι ≫ evalAtVertex x C)) :
    IsExact G := by
  have := quasicategory_spectrumObjects C
  refine (preservesFiniteLimits_iff_isExact hD
    (isStable_spectrumObjects_of_isPresentable hC)).1 fun K _ q hq ↦ ?_
  refine (isLimitDiagram_iff_comp_reducedExcisiveFunctors_ι
    (fun p ↦ exists_limitDiagram_of_finite hC p) (q ≫ G)).2 ?_
  let c : simplicialLeftCone K ⟶ (ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj C :=
    q ≫ G ≫ (spectrumObjects C).ι
  have h (x) : IsLimitDiagram (c ≫ evalAtVertex x C) :=
    (congrArg IsLimitDiagram (Category.assoc q (G ≫ _) _)).mpr (hG x K q hq)
  exact (isLimitDiagram_functor_iff c fun x ↦ ⟨_, (Category.assoc _ c _).symm, h x⟩).2 h

/-- Let `G` be a functor from a presentable stable ∞-category to the spectrum objects of a
presentable ∞-category. If the value of `G` at each pointed finite space preserves finite limits and
the composite of `G` with `Ω^∞` has a left adjoint, then `G` has a left adjoint. -/
theorem exists_leftAdjoint_of_forall_evalAtVertex (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hD : IsPresentableQuasicategory.{u, u + 1} D) (hDs : IsStableQuasicategory D)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    (G : D ⟶ (spectrumObjects C : SSet.{u + 1}))
    (hG : ∀ x, PreservesFiniteLimits (G ≫ (spectrumObjects C).ι ≫ evalAtVertex x C))
    (h : ∃ L : C ⟶ D, IsQuasicategoryLeftAdjoint L (G ≫ omegaInfinity C z)) :
    ∃ L : (spectrumObjects C : SSet.{u + 1}) ⟶ D, IsQuasicategoryLeftAdjoint L G :=
  (exists_leftAdjoint_iff_comp_omegaInfinity hC hD hDs z G (isExact_of_forall_evalAtVertex hC
    (isStable_iff_isStableQuasicategory.2 hDs) G hG)).2 h

end HigherAlgebra.Spectra
