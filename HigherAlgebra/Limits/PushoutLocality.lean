module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter7.ClosedComplementLocality
-- The upstream lemma `representedEquivalences_pushout` is private. The public results that use it
-- assume small colimits or work in a slice of a presentable quasicategory. The functor
-- `representedBy` in its proof is not exposed either, so the lemma cannot be proved again here.
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

/-!
# Pushouts of arrows that are inverted by the maps to an object

Let `z` be an object of a quasicategory. An arrow `f : a ⟶ b` is inverted by the maps to `z` if
precomposition with `f` is an equivalence from the space of maps `b ⟶ z` to the space of maps
`a ⟶ z`. We show that this property is stable under pushouts; no other colimits are needed. We also
show that `f` has the property if both spaces are contractible.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.StronglySaturatedClasses (squareLeftEdge squareRightEdge)
open LeanFormalizations.Quasicategories (leftMappingSpace leftJoinExtensionsProjection
  rightFibrations_leftJoinExtensionsProjection KanHomotopyCategory)
open SSet (Edge stdSimplex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

/-- A map between contractible Kan complexes is an isomorphism in the homotopy category of
spaces. -/
private theorem isIso_of_isWeaklyContractible {A B : KanHomotopyCategory.{u}} (f : A ⟶ B)
    (hA : IsWeaklyContractible A.obj) (hB : IsWeaklyContractible B.obj) : IsIso f := by
  have := A.isKan
  have := B.isKan
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  obtain ⟨f, rfl⟩ := Quot.exists_rep f
  refine (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse f).2
    ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan f).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 ?_))
  refine simplicialGeometricWeakEquivalences.of_postcomp f (stdSimplex.isTerminalObj₀.from _) hB ?_
  rwa [stdSimplex.isTerminalObj₀.hom_ext (f ≫ _) (stdSimplex.isTerminalObj₀.from _)]

variable {C : SSet.{u}} [C.Quasicategory]

/-- An edge `e : a ⟶ b` is inverted by the maps to `z` if the mapping spaces from `a` to `z` and
from `b` to `z` are contractible. -/
theorem isIso_nativePrecomposition_of_isWeaklyContractible {a b z : C _⦋0⦌} (e : Edge a b)
    (ha : IsWeaklyContractible (leftMappingSpace a z))
    (hb : IsWeaklyContractible (leftMappingSpace b z)) :
    IsIso (nativePrecomposition z (SSet.yonedaEquiv.symm e.edge)) := by
  have key {x : C _⦋0⦌} (hx : IsWeaklyContractible (leftMappingSpace x z)) {f : Δ[0] ⟶ C}
      (hf : f = SSet.const x) : IsWeaklyContractible (KanHomotopyCategory.rightVertexFiber
        (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z))
        (rightFibrations_leftJoinExtensionsProjection _) f).obj := by
    subst hf
    exact (ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace
      x z).1 hx
  refine isIso_of_isWeaklyContractible _ (key hb ?_) (key ha ?_)
  · rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

/-- If the edge `00 ⟶ 01` of a pushout square is inverted by the maps to `z`, then so is the edge
`10 ⟶ 11`. -/
theorem _root_.HigherToposTheory.IsPushoutSquare.isIso_nativePrecomposition
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPushoutSquare σ) (z : C _⦋0⦌)
    (h : IsIso (nativePrecomposition z (squareLeftEdge σ))) :
    IsIso (nativePrecomposition z (squareRightEdge σ)) := by
  rw [isIso_nativePrecomposition_iff_representedEdge] at h ⊢
  exact (StronglySaturatedClasses.isStableUnderPushouts_iff_left_right _).1
    ((StronglySaturatedClasses.isStableUnderPushouts_iff_arrowCoherentPushoutSquare
      {f | IsEquivalenceEdge (representedEdge z f)}).2
        fun hs ↦ representedEquivalences_pushout z hs) σ hσ h

end HigherAlgebra.Limits
