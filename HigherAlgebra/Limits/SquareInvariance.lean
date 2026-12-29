module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SaturatedPushoutSquares
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Invariance of pullback and pushout squares

Pullback and pushout squares in a quasicategory are invariant under homotopies of squares and under
categorical equivalences.

The opposite of a square reverses all its edges. Here it is combined with the interchange of the two
directions, so that the vertices 01 and 10 stay in place. This operation interchanges pullback
squares and pushout squares, and it sends the top edge to the right edge.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

section Homotopy

variable {C : SSet.{u}} [C.Quasicategory] {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}

/-- A square homotopic to a pullback square is a pullback square. -/
theorem isPullbackSquare_iff_of_areHomotopic (h : AreHomotopic σ τ) :
    IsPullbackSquare σ ↔ IsPullbackSquare τ :=
  isLimitDiagram_iff_of_areHomotopic (h.comp_left _)

/-- A square homotopic to a pushout square is a pushout square. -/
theorem isPushoutSquare_iff_of_areHomotopic (h : AreHomotopic σ τ) :
    IsPushoutSquare σ ↔ IsPushoutSquare τ :=
  isColimitDiagram_iff_of_areHomotopic (h.comp_left _)

variable {D : SSet.{u}} [D.Quasicategory] {F : C ⟶ D}

/-- A categorical equivalence preserves and reflects pullback squares. -/
theorem isPullbackSquare_comp_iff_of_categoricalEquivalences
    (hF : SSet.categoricalEquivalences F) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare (σ ≫ F) ↔ IsPullbackSquare σ :=
  isLimitDiagram_comp_iff_of_categoricalEquivalences hF (horn22LeftConeIsoSquare.hom ≫ σ)

/-- A categorical equivalence preserves and reflects pushout squares. -/
theorem isPushoutSquare_comp_iff_of_categoricalEquivalences
    (hF : SSet.categoricalEquivalences F) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare (σ ≫ F) ↔ IsPushoutSquare σ :=
  isColimitDiagram_comp_iff_of_categoricalEquivalences hF (horn20RightConeIsoSquare.hom ≫ σ)

end Homotopy

section Opposite

variable {C : SSet.{u}}

/-- The square in the opposite simplicial set with all edges reversed and the two directions
interchanged. The vertices 01 and 10 stay in place. -/
@[expose] noncomputable def oppositeSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C.op :=
  (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ squareOpIso.inv ≫ SSet.opFunctor.map σ

/-- The reversed edge in the opposite simplicial set. -/
@[expose] noncomputable def oppositeEdge (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶ C.op :=
  (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f

/-- The vertex 01 of the opposite square. -/
theorem oppositeSquare_app_zero_one (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (oppositeSquare σ).app (op ⦋0⦌) (squareShapeVertex 0 1) =
      SSet.opObjEquiv.symm (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) := rfl

/-- The right edge of the opposite square is the reversed top edge. -/
theorem squareRightEdge_oppositeSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    squareRightEdge (oppositeSquare σ) = oppositeEdge (squareTopEdge σ) :=
  SSet.yonedaEquiv.injective rfl

/-- The top edge of the opposite square is the reversed right edge. -/
theorem squareTopEdge_oppositeSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    squareTopEdge (oppositeSquare σ) = oppositeEdge (squareRightEdge σ) :=
  SSet.yonedaEquiv.injective rfl

/-- Every square in the opposite simplicial set is the opposite of a square. -/
theorem oppositeSquare_surjective : Function.Surjective (oppositeSquare (C := C)) := by
  intro τ
  have : SSet.opFunctor.{u}.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
  obtain ⟨σ, hσ⟩ := SSet.opFunctor.map_surjective
    (squareOpIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).inv ≫ τ)
  exact ⟨σ, by simp [oppositeSquare, hσ]⟩

/-- Every edge in the opposite simplicial set is a reversed edge. -/
theorem oppositeEdge_surjective : Function.Surjective (oppositeEdge (C := C)) := by
  intro g
  have : SSet.opFunctor.{u}.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
  obtain ⟨f, hf⟩ := SSet.opFunctor.map_surjective ((SSet.stdSimplex.opIso ⦋1⦌).hom ≫ g)
  exact ⟨f, by simp [oppositeEdge, hf]⟩

/-- The opposite of a square is a pullback square exactly when the square is a pushout square. -/
theorem isPullbackSquare_oppositeSquare_iff (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare (oppositeSquare σ) ↔ IsPushoutSquare σ :=
  (isPullbackSquare_swap _).trans (isPushoutSquare_iff_isPullbackSquare_op σ).symm

/-- The opposite of a square is a pushout square exactly when the square is a pullback square. -/
theorem isPushoutSquare_oppositeSquare_iff (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare (oppositeSquare σ) ↔ IsPullbackSquare σ :=
  (SaturatedPushoutSquares.isPushoutSquare_swap_iff _).trans
    (isPullbackSquare_iff_isPushoutSquare_op σ).symm

end Opposite

end HigherAlgebra.Limits
