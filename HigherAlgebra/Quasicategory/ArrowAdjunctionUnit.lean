module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.AdjunctionUnit
import HigherAlgebra.Fibrations.CartesianPostcomposition
import HigherAlgebra.Quasicategory.ArrowCocartesianEdges
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions

/-!
# Units of adjunctions between arrows and objects

Let `G : C ⟶ Fun(Δ¹, C)` be a fully faithful functor whose values have a final source. Let `η` be a
transformation from the identity of `Fun(Δ¹, C)` to `c ≫ G`. Each component of `η` is a square. We
show that `η` is the unit of an adjunction if all these squares are pushouts.

A pushout square is a coCartesian edge for the source of arrows. Composition with such an edge is an
equivalence on maps into an arrow with a final source.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint isInitial_op_of_isFinal
  isIso_toKanHomotopyCategory_map_iff_of_kan opEdgeMap toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

-- HigherToposTheory has this statement only as a private lemma.
/-- The map that classifies the opposite of an edge is the opposite of the map that classifies the
edge. -/
private theorem yonedaEquiv_symm_opEdge {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    SSet.yonedaEquiv.symm (opEdge e).edge = opEdgeMap (SSet.yonedaEquiv.symm e.edge) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, opEdge_edge, opEdgeMap, SSet.yonedaEquiv_comp]
  obtain ⟨g, hg⟩ := SSet.yonedaEquiv.surjective e.edge
  rw [← hg, Equiv.symm_apply_apply]
  have h : SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋1⦌).inv =
      opObjEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
    apply opObjEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h]
  change _ = opObjEquiv.symm (g.app _ (SSet.yonedaEquiv (𝟙 _)))
  rw [← SSet.yonedaEquiv_comp, Category.id_comp]

/-- Let `G` be a fully faithful functor from `C` to its arrows, with final sources. A transformation
from the identity of arrows to `c ≫ G` is a unit if every component is a pushout square. -/
theorem isUnit_of_isPushoutSquare {C : SSet.{u}} [C.Quasicategory]
    {c : (ihom (Δ[1] : SSet.{u})).obj C ⟶ C} {G : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hG : SimplicialMap.IsFullyFaithful G)
    (hG₀ : ∀ z : C _⦋0⦌, IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) (G.app (op ⦋0⦌) z)))
    (η : AdjunctionUnitTransformation c G)
    (hη : ∀ f : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
      IsPushoutSquare (uncurry (IntervalCorrespondence.intervalEdge f ≫ η.h))) :
    η.IsUnit := by
  intro f z
  let A := (ihom (Δ[1] : SSet.{u})).obj C
  let : A.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  -- The functor `G` is an equivalence on mapping spaces.
  have h₁ : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map G) (opObjEquiv.symm z) (opObjEquiv.symm (c.app (op ⦋0⦌) f)))) := by
    have hiff :=
      SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        (opFunctor.map G)
    have h := hiff.1 (SimplicialMap.isFullyFaithful_op hG) (opObjEquiv.symm z)
      (opObjEquiv.symm (c.app (op ⦋0⦌) f))
    have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (opObjEquiv.symm z : C.op _⦋0⦌) (opObjEquiv.symm (c.app (op ⦋0⦌) f))
    have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      ((opFunctor.map G).app (op ⦋0⦌) (opObjEquiv.symm z : C.op _⦋0⦌))
      ((opFunctor.map G).app (op ⦋0⦌) (opObjEquiv.symm (c.app (op ⦋0⦌) f)))
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h
  -- So is composition with the component of `η`, a coCartesian edge for the source.
  have : InnerFibration (opFunctor.map (arrowEndpoint C 0)) :=
    innerFibration_op_arrowEndpoint_zero C
  have h₂ : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
        (opObjEquiv.symm (G.app (op ⦋0⦌) z) : A.op _⦋0⦌) (opEdge (η.component f)))) := by
    refine Fibrations.isIso_postcompose_of_isCartesianEdge_of_isInitial
      (opFunctor.map (arrowEndpoint C 0)) _ _ ?_ (isInitial_op_of_isFinal (hG₀ z))
    have h := (isCocartesianEdge_arrowEndpoint_zero_iff_isPushoutSquare _).2 (hη f)
    rw [← AdjunctionUnitTransformation.component_yoneda] at h
    exact (congrArg _ (yonedaEquiv_symm_opEdge _)).mpr h
  exact (congrArg (fun g => IsIso g) (toKanHomotopyCategory.map_comp _ _)).mpr
    (IsIso.comp_isIso' h₁ h₂)

end HigherAlgebra.Quasicategory
