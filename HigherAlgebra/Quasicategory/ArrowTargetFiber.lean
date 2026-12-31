module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitFiber
-- `overcategoryPointEdge` is not exposed, and no lemma compares it with the vertices of a slice.
import all HigherToposTheory.Chapter4.FullSubcategoryComma
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization.Core
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.GeneralizedHypercoverings
import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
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
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram overcategoryPointEdge)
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

omit [C.Quasicategory] in
/-- The two descriptions of the arrow given by a vertex of the arrow category agree. -/
private theorem arrowVertexEquiv_eq (w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    arrowVertexEquiv C w = (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm w := by
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).surjective w
  rw [Equiv.symm_apply_apply]
  exact (arrowVertexEquiv C).apply_symm_apply f

/-- An object of the slice over `c` is final if and only if its structure map is an equivalence. -/
private theorem isFinal_overcategory_iff (c : C _⦋0⦌) (q : (Δ[0] : SSet.{u}) ⟶ C)
    (hq : SSet.const c = q) (y : (simplicialOvercategory q : SSet.{u}) _⦋0⦌) :
    IsFinal (simplicialOvercategory q) y ↔ IsEquivalenceEdge
      ((simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv q y).val) := by
  subst hq
  conv_lhs => rw [← overcategoryVertex_overVertexEdgeStruct c y]
  rw [isFinal_overcategoryVertex_iff]
  exact ⟨isIso_homMk_of_edge_eq _ _ rfl, isIso_homMk_of_edge_eq _ _ rfl⟩

/-- An arrow with target `c` is final among the arrows with target `c` if and only if it is an
equivalence. -/
theorem isFinal_arrowTargetFiber_iff (c : C _⦋0⦌)
    (x : (strictFiber (arrowEndpoint C 1) c) _⦋0⦌) :
    IsFinal (strictFiber (arrowEndpoint C 1) c) x ↔ IsEquivalenceEdge
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
        ((pullback.fst (arrowEndpoint C 1) (SSet.const c)).app (op ⦋0⦌) x)) := by
  have key (q : (Δ[0] : SSet.{u}) ⟶ C) (hq : SSet.yonedaEquiv.symm c = q)
      (x : (fixedTargetArrowFiber q) _⦋0⦌) : IsFinal (fixedTargetArrowFiber q) x ↔
        IsEquivalenceEdge ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
          ((pullback.fst (arrowEndpoint C 1) q).app (op ⦋0⦌) x)) := by
    subst hq
    have : InnerFibration (pullback.snd (arrowEndpoint C 1) (SSet.yonedaEquiv.symm c)) :=
      (innerFibration_iff _).2 (MorphismProperty.pullback_snd _ _
        ((innerFibration_iff _).1 (arrowTarget_innerFibration (X := C))))
    have : (fixedTargetArrowFiber (SSet.yonedaEquiv.symm c)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd _ _)
    have := quasicategory_simplicialOvercategory (SSet.yonedaEquiv.symm c)
    obtain ⟨y, rfl⟩ := overcategoryToFixedTargetArrowFiber_surjective_vertices c x
    rw [← ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _)]
    have h : (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
        ((pullback.fst (arrowEndpoint C 1) (SSet.yonedaEquiv.symm c)).app (op ⦋0⦌)
          ((overcategoryToFixedTargetArrowFiber (SSet.yonedaEquiv.symm c)).app (op ⦋0⦌) y)) =
        overcategoryPointEdge c y :=
      (arrowVertexEquiv_eq _).symm.trans (arrowVertexEquiv_fixedTargetSliceComparison c y)
    rw [h]
    exact isFinal_overcategory_iff c _ (SSet.yonedaEquiv_symm_zero c).symm y
  exact key _ (SSet.yonedaEquiv_symm_zero c) x

end HigherAlgebra.Quasicategory
