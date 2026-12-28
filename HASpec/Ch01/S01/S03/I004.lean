module

public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero IsStableQuasicategory)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.1.3.4 (p. 31). Let `C` be a pointed quasicategory. The first
clause is the printed statement. It says that `C` is stable if and only if
(1) every diagram in `C` indexed by a finite simplicial set has a limit and a colimit, and
(2) a coherent square in `C` is a pushout exactly when it is a pullback.

The local predicate `Stable` lists the three conditions of 1.1.1.9. As in 1.1.1.4, a triangle is a
square with a zero object at the vertex 01. In (2) no vertex has to be a zero object. The empty
diagram is finite, so (1) includes an initial and a final object.

The second clause is an addition. It says that these conditions agree with the predicate
`IsStableQuasicategory` of the shared library. That predicate asks for a zero object, for pullbacks
and pushouts, and for condition (2). -/
@[expose] public def HASpec.stableCharacterization : Prop :=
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
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    (Stable C ↔
      (∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
        (∃ c, IsInfinityLimit p c) ∧ ∃ c, IsInfinityColimit p c) ∧
      ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ ↔ IsPullbackSquare σ) ∧
    (Stable C ↔ IsStableQuasicategory C)
