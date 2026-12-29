module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Equivalences in a quasicategory

An edge of a quasicategory is an equivalence if its class in the homotopy category is an
isomorphism. Equivalences are coCartesian for every inner fibration. A map `F : X ⟶ Y` of
quasicategories is a categorical fibration if and only if it is an inner fibration and every
equivalence `F(x) ⟶ y` of `Y` is the image of an equivalence of `X` with source `x`.
-/

public section

open CategoryTheory HomotopicalAlgebra Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge isCocartesianEdge_iff_shared
  isIso_homMk_iff_nonempty_invStruct)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration
  isCategoricalFibration_iff_categoricalFibrations)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- An edge whose class in the homotopy category is an isomorphism is coCartesian for every inner
fibration. -/
theorem isCocartesianEdge_of_isIso_homMk {X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] {x y : X _⦋0⦌} (e : Edge x y) [IsIso (homMk e)] :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) :=
  (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p _
      ((isIso_homMk_iff_nonempty_invStruct _).1 ((isEquivalenceEdge_edge_iff e).2 ‹_›)))

/-- A map of quasicategories is a categorical fibration if and only if it is an inner fibration and
every equivalence `F(x) ⟶ y` is the image of an equivalence with source `x`. -/
theorem isCategoricalFibration_iff_exists_edge {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] (F : X ⟶ Y) :
    IsCategoricalFibration F ↔ InnerFibration F ∧
      ∀ (x : X _⦋0⦌) (y : Y _⦋0⦌) (e : Edge (F.app (op ⦋0⦌) x) y),
        IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) →
        ∃ (x' : X _⦋0⦌) (l : Edge x x'), IsEquivalenceEdge (SSet.yonedaEquiv.symm l.edge) ∧
          F.app (op ⦋1⦌) l.edge = e.edge := by
  rw [isCategoricalFibration_iff_categoricalFibrations,
    categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges]
  refine and_congr_right fun _ ↦ ⟨fun h x y e he ↦ ?_, fun h a e ha he ↦ ?_⟩
  · obtain ⟨l, hl, hlF, hinv⟩ := h (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm e.edge)
      (by rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero])
      ((isIso_homMk_iff_nonempty_invStruct _).1 he)
    refine ⟨_, Edge.mk (SSet.yonedaEquiv l) ?_ rfl, ?_, ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hl, Equiv.apply_symm_apply]
    · change IsEquivalenceEdge (SSet.yonedaEquiv.symm (SSet.yonedaEquiv l))
      rw [Equiv.symm_apply_apply]
      exact (isIso_homMk_iff_nonempty_invStruct _).2 hinv
    · change F.app _ (SSet.yonedaEquiv l) = _
      rw [← SSet.yonedaEquiv_comp, hlF, Equiv.apply_symm_apply]
  · obtain ⟨x', l, hl, hlF⟩ := h (SSet.yonedaEquiv a) _ (Edge.mk (SSet.yonedaEquiv e)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← ha, SSet.yonedaEquiv_comp]) rfl)
      (by
        change IsEquivalenceEdge (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e))
        rw [Equiv.symm_apply_apply]
        exact (isIso_homMk_iff_nonempty_invStruct _).2 he)
    refine ⟨SSet.yonedaEquiv.symm l.edge, ?_, ?_, (isIso_homMk_iff_nonempty_invStruct _).1 hl⟩
    · rw [l.δ_one_yonedaEquiv_symm, Equiv.symm_apply_apply]
    · rw [SSet.yonedaEquiv_symm_comp, hlF]
      exact Equiv.symm_apply_apply _ _

end HigherAlgebra.Quasicategory
