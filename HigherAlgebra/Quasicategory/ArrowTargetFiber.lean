module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherAlgebra.Quasicategories.RepresentedMorphisms
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitFiber
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import HigherToposTheory.Chapter6.TruncatedMorphismReflection
import HigherToposTheory.Chapter7.PostnikovDiagonalTower

/-!
# Pullback squares and final objects among the arrows with a fixed target

Let `C` be an ∞-category and `c` an object of `C`. The fiber over `c` of the target evaluation
`Fun(Δ¹, C) ⟶ C` is a model of the ∞-category of objects of `C` over `c`. We show that

* if `C` has pullbacks, then a square in this fiber is a pullback square if and only if the square
  of its sources is a pullback square in `C`;
* an arrow with target `c` is a final object of this fiber if and only if it is an equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : SSet.{u}} [C.Quasicategory]

/-- Let `C` have pullbacks. A square of arrows with the fixed target `c` is a pullback square if and
only if the square of the sources is a pullback square in `C`. -/
theorem isPullbackSquare_arrowTargetFiber_iff (hC : IsCartesianFibration (arrowEndpoint C 1))
    (c : C _⦋0⦌) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ strictFiber (arrowEndpoint C 1) c) :
    IsPullbackSquare σ ↔ IsPullbackSquare (σ ≫ pullback.fst _ _ ≫ arrowEndpoint C 0) := by
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have := hC.innerFibration
  let τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C := σ ≫ pullback.fst _ _
  have hτ : IsPullbackSquare (τ ≫ arrowEndpoint C 1) := by
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, IsPullbackSquare,
      SSet.comp_const]
    exact isLimitDiagram_const_of_isWeaklyContractible isWeaklyContractible_horn22 _
  have h₁ : IsPullbackSquare σ ↔ IsPullbackSquare τ := by
    refine (isLimitDiagram_fiber_iff_isRelativeLimitDiagram
      (isCocartesianFibration_arrowEndpoint_one C) c (IsPullback.of_hasPullback _ _) _).trans ?_
    rw [isRelativeLimitDiagram_iff_comp (arrowEndpoint C 1) (terminal.from C)
      ((isRelativeLimitDiagram_terminal_iff _).2 ?_), terminal.comp_from,
      isRelativeLimitDiagram_terminal_iff]
    · rfl
    · exact hτ
  rw [h₁, ← Category.assoc]
  exact ⟨fun h ↦ SliceClassification.isPullbackSquare_evaluation hC h _,
    fun h ↦ Chapter5.ArrowLimits.isLimitDiagram_arrow_of_eval _ h hτ⟩

/-- An arrow with target `c` is final among the arrows with target `c` if and only if it is an
equivalence. -/
theorem isFinal_arrowTargetFiber_iff (c : C _⦋0⦌)
    (x : (strictFiber (arrowEndpoint C 1) c) _⦋0⦌) :
    IsFinal (strictFiber (arrowEndpoint C 1) c) x ↔ IsEquivalenceEdge
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
        ((pullback.fst (arrowEndpoint C 1) (SSet.const c)).app (op ⦋0⦌) x)) := by
  let v := (pullback.fst (arrowEndpoint C 1) (SSet.const c)).app (op ⦋0⦌) x
  have hv : (arrowEndpoint C 1).app (op ⦋0⦌) v = c :=
    (ConcreteCategory.congr_hom (congr_app
      (pullback.condition (f := arrowEndpoint C 1) (g := SSet.const c)) (op ⦋0⦌)) x).trans (by simp)
  have he : arrowVertexEquiv C v = (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm v := by
    obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).surjective v
    rw [← hf, Equiv.symm_apply_apply]
    exact (arrowVertexEquiv C).apply_symm_apply f
  have h := mem_truncatedArrowFullSubcategory_zero_iff_isFiberFinal v
  rw [isFiberFinal_iff _ hv, strictFiberVertex_fst_self] at h
  refine h.symm.trans ((mem_fullSubcategory_obj_zero _ v).trans ?_)
  change arrowVertexEquiv C v ∈ truncatedArrows C 0 ↔ _
  rw [he, mem_truncatedArrows_zero_iff]
  exact (Quasicategories.Represents.isEquivalenceEdge_iff
    ⟨_, Equiv.symm_apply_apply _ _, rfl⟩).symm

end HigherAlgebra.Quasicategory
