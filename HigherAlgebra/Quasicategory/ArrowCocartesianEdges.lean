module

public import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.SquareShapeComparison
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# CoCartesian edges for the source of arrows

Let `C` be a quasicategory. An edge of `Fun(Δ¹, C)` is a square in `C`. It is coCartesian for the
map that sends an arrow to its source exactly when the square is a pushout.

This is deduced from the dual statement, on Cartesian edges for the target and pullback squares. The
proof identifies the opposite of `Fun(Δ¹, C)` with `Fun(Δ¹, Cᵒᵖ)`. This exchanges source and target
and reverses squares.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint opEdgeMap curry_arrowEndpoint
  leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

private instance : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor

private instance : PreservesLimits opFunctor.{u} :=
  opEquivalence.toAdjunction.rightAdjoint_preservesLimits

private instance : MonoidalClosedFunctor opFunctor.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor.{u}
    opEquivalence.{u}.toAdjunction

/-- The opposite of the arrows of `C` is the arrows of the opposite of `C`. -/
private noncomputable def arrowOpIso (C : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj C).op ≅ (ihom (Δ[1] : SSet.{u})).obj C.op :=
  asIso ((expComparison opFunctor (Δ[1] : SSet.{u})).app C) ≪≫
    { hom := (pre (stdSimplex.opIso ⦋1⦌).inv).app C.op
      inv := (pre (stdSimplex.opIso ⦋1⦌).hom).app C.op
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl }

private theorem uncurry_comp_arrowOpIso {C T : SSet.{u}} (f : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    uncurry (opFunctor.map f ≫ (arrowOpIso C).hom) = (stdSimplex.opIso ⦋1⦌).inv ▷ T.op ≫
      inv (CartesianMonoidalCategory.prodComparison opFunctor (Δ[1] : SSet.{u}) T) ≫
        opFunctor.map (uncurry f) := by
  change uncurry (opFunctor.map f ≫ (expComparison opFunctor (Δ[1] : SSet.{u})).app C ≫
    (pre (stdSimplex.opIso ⦋1⦌).inv).app C.op) = _
  rw [← Category.assoc, uncurry_pre_app, uncurry_natural_left, uncurry_expComparison,
    ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc, ← Functor.map_comp,
    ← uncurry_eq]

private theorem leftCylinderEndpoint_one_comp_opIso_inv (T : SSet.{u}) :
    leftCylinderEndpoint 1 T.op ≫ (stdSimplex.opIso ⦋1⦌).inv ▷ T.op =
      opFunctor.map (leftCylinderEndpoint 0 T) ≫
        CartesianMonoidalCategory.prodComparison opFunctor (Δ[1] : SSet.{u}) T := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
      CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      stdSimplex.ext _ _ fun i => rfl
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd, Category.assoc,
      CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp]
    simp [leftCylinderEndpoint]

private theorem arrowOpIso_hom_arrowEndpoint (C : SSet.{u}) :
    (arrowOpIso C).hom ≫ arrowEndpoint C.op 1 = opFunctor.map (arrowEndpoint C 0) := by
  have h := uncurry_comp_arrowOpIso (𝟙 ((ihom (Δ[1] : SSet.{u})).obj C))
  have h₀ := curry_arrowEndpoint 0 (uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj C)))
  rw [curry_uncurry, Category.id_comp] at h₀
  have h₁ := curry_arrowEndpoint 1 (uncurry (arrowOpIso C).hom)
  rw [curry_uncurry] at h₁
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [h₁, h, h₀, Functor.map_comp, ← Category.assoc, leftCylinderEndpoint_one_comp_opIso_inv,
    Category.assoc, IsIso.hom_inv_id_assoc]

private theorem uncurry_opEdgeMap {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    uncurry (opEdgeMap F ≫ (arrowOpIso C).hom) = squareOpIso.inv ≫ opFunctor.map (uncurry F) := by
  change uncurry ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map F ≫ (arrowOpIso C).hom) = _
  rw [uncurry_natural_left, uncurry_comp_arrowOpIso, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq]
  rfl

/-- The opposite of the source map of arrows in a quasicategory is an inner fibration. -/
theorem innerFibration_op_arrowEndpoint_zero (C : SSet.{u}) [C.Quasicategory] :
    InnerFibration (opFunctor.map (arrowEndpoint C 0)) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [innerFibration_iff, ← arrowOpIso_hom_arrowEndpoint]
  exact innerFibrations.comp_mem _ _ (innerFibrations.of_isIso _)
    ((innerFibration_iff _).1 arrowTarget_innerFibration)

/-- An edge of the arrows of a quasicategory is coCartesian for the source exactly when it is a
pushout square. -/
theorem isCocartesianEdge_arrowEndpoint_zero_iff_isPushoutSquare {C : SSet.{u}} [C.Quasicategory]
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    IsCocartesianEdge (arrowEndpoint C 0) F ↔ IsPushoutSquare (uncurry F) := by
  let : C.op.Quasicategory := quasicategory_op
  have pb : IsPullback (arrowOpIso C).hom (opFunctor.map (arrowEndpoint C 0))
      (arrowEndpoint C.op 1) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [Category.comp_id, arrowOpIso_hom_arrowEndpoint]⟩
  rw [isPushoutSquare_iff_isPullbackSquare_op, ← uncurry_opEdgeMap,
    ← isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  refine ⟨fun h => ?_, isCartesianEdge_of_isPullback pb _⟩
  refine isCartesianEdge_of_isPullback (q := (arrowOpIso C).inv) (g := 𝟙 _)
    (p := opFunctor.map (arrowEndpoint C 0)) (.of_horiz_isIso ⟨?_⟩) _ ?_
  · rw [Category.comp_id, Iso.inv_comp_eq, arrowOpIso_hom_arrowEndpoint]
  · rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact h

end HigherAlgebra.Quasicategory
