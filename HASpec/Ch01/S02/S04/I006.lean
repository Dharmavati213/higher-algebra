module

public import HigherToposTheory.Chapter4.EffectiveIdempotentRestriction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Idempotents.Basic

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.2.4.6 (p. 69). A stable ∞-category `C` is idempotent complete if and
only if its homotopy category is idempotent complete.

The two sides use two different notions.
1. For the ∞-category `C` this is `HigherToposTheory.IsIdempotentComplete` (Higher Topos Theory,
   4.4.5). An idempotent is a coherent diagram `Idem ⟶ C`. The condition says that every such
   diagram extends to the walking retract `Idem⁺`. By Higher Topos Theory, Corollary 4.4.5.15,
   this is the same as a colimit, or a limit, for every such diagram.
2. For the ordinary category `C.HomotopyCategory` this is Mathlib's predicate. Every morphism
   `p : X ⟶ X` with `p ≫ p = p` splits.

The predicate `Stable` lists the three conditions of 1.1.1.9. The simplicial set `C` lies in an
arbitrary universe `u`. -/
@[expose] public def HASpec.stableIdempotentCompleteIff : Prop :=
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
    (HigherToposTheory.IsIdempotentComplete C ↔
      CategoryTheory.IsIdempotentComplete C.HomotopyCategory)
