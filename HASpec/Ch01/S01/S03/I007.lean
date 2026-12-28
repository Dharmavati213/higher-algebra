module

public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 1.1.3.7 (p. 33). If `C` is a stable ∞-category, then the idempotent
completion of `C` is stable.

The predicate `IsIdempotentCompletion f` for a functor `f : C ⟶ D` is Higher Topos Theory,
Definition 5.1.4.1. It says that `f` is fully faithful, that every idempotent in `D` is effective,
and that every object of `D` is a retract of an object `f c`. An idempotent is a coherent diagram,
not only an idempotent of the homotopy category.

The first clause says that `C` has an idempotent completion `D`. It is in the same universe as `C`.
The second clause says that every idempotent completion of `C` is stable. So the result does not
depend on a construction. The predicate `Stable` lists the three conditions of 1.1.1.9 and is
applied to `C` and to `D`.

The source does not assume that `C` is small. Here `C` is a simplicial set in an arbitrary
universe `u`, with no other restriction on its size. -/
@[expose] public def HASpec.idempotentCompletionStable : Prop :=
  let corner {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex 0 1)
  let FiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (corner σ) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (corner σ) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{u}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (corner σ) →
      (FiberSequence σ ↔ CofiberSequence σ)
  ∀ (C : SSet.{u}) [C.Quasicategory], Stable C →
    (∃ (D : SSet.{u}) (_ : D.Quasicategory) (f : C ⟶ D), IsIdempotentCompletion f) ∧
      ∀ (D : SSet.{u}) [D.Quasicategory] (f : C ⟶ D), IsIdempotentCompletion f → Stable D
