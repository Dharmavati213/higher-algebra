module

public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.1.4.3 (p. 34). Let `C a` be stable quasicategories, for `a` in a
small set `A`. Then their product is a stable quasicategory. A functor `F` from a stable
quasicategory `D` to the product is exact if and only if its composite with each projection is
exact.

The product is the product of simplicial sets, taken in each degree. The set `A` is arbitrary, so
it can be infinite or empty. The predicate `Stable` lists the three conditions of 1.1.1.9. The
predicate `Exact` is the definition in the text before 1.1.4.1. -/
@[expose] public def HASpec.stableProduct : Prop :=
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
  ∀ (A : Type u) (C : A → SSet.{u}) [∀ a, (C a).Quasicategory], (∀ a, Stable (C a)) →
    ((∏ᶜ C).Quasicategory ∧ Stable (∏ᶜ C)) ∧
    ∀ (D : SSet.{u}) [D.Quasicategory], Stable D → ∀ F : D ⟶ ∏ᶜ C,
      (Exact F ↔ ∀ a, Exact (F ≫ Limits.Pi.π C a))
