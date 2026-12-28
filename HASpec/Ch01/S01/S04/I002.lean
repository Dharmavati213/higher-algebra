module

public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.1.4.2 (p. 34). Take a commutative square of quasicategories
`G' ≫ F = F' ≫ G`, with `G' : C' ⟶ C`, `F' : C' ⟶ D'`, `F : C ⟶ D` and `G : D' ⟶ D`. Assume that
it is homotopy Cartesian, that `C`, `D'` and `D` are stable, and that `F` and `G` are exact. Then
(1) `C'` is stable;
(2) `F'` and `G'` are exact;
(3) a functor `H` from a stable quasicategory `E` to `C'` is exact if and only if its composites
with `F'` and with `G'` are exact.

Homotopy Cartesian means a homotopy pullback in the Joyal model structure on simplicial sets. The
square need not be a strict pullback, and neither `F` nor `G` has to be a categorical fibration.
The predicate `Stable` lists the three conditions of 1.1.1.9. The predicate `Exact` is the
definition in the text before 1.1.4.1. -/
@[expose] public def HASpec.stablePullback : Prop :=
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
  let Exact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
  ∀ (C' C D' D : SSet.{u}) [C'.Quasicategory] [C.Quasicategory] [D'.Quasicategory]
    [D.Quasicategory] (G' : C' ⟶ C) (F' : C' ⟶ D') (F : C ⟶ D) (G : D' ⟶ D)
    (sq : CommSq G' F' F G), IsJoyalHomotopyPullback sq →
    Stable C → Stable D' → Stable D → Exact F → Exact G →
      Stable C' ∧ (Exact F' ∧ Exact G') ∧
      ∀ (E : SSet.{u}) [E.Quasicategory], Stable E → ∀ H : E ⟶ C',
        (Exact H ↔ Exact (H ≫ F') ∧ Exact (H ≫ G'))
