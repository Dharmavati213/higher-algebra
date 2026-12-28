module

public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u v

/-- Higher Algebra, Proposition 1.1.3.6 (p. 32). Let `C` be a small stable ∞-category and `κ` a
regular cardinal. Then `Ind_κ(C)` is a stable ∞-category.

`Ind_κ(C)` is `indObjects C κ`, which is Higher Topos Theory, Definition 5.3.5.1. It is the full
subcategory of the ∞-category of presheaves of spaces on `C` on those presheaves `F` for which the
total space of the right fibration over `C` classified by `F` is `κ`-filtered. An ∞-category is
`κ`-filtered if every diagram in it on a simplicial set with fewer than `κ` nondegenerate simplices
extends to a cone under the diagram.

Small means that `C` is a simplicial set in the universe `u`. The spaces used for the presheaves are
the Kan complexes in `u`. So the presheaves and `Ind_κ(C)` are simplicial sets in the universe
`u + 1`. The universe `u` is arbitrary. The cardinal `κ` is any regular cardinal in any universe.
This includes the countable cardinal, which gives `Ind(C)`, and there is no upper bound on `κ`.

The predicate `Stable` lists the three conditions of 1.1.1.9 for `C`. The predicate `Stable'` lists
the same conditions one universe higher, for `Ind_κ(C)`. -/
@[expose] public def HASpec.indStable : Prop :=
  let Stable (C : SSet.{u}) : Prop :=
    let FiberSequence (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPullbackSquare σ
    let CofiberSequence (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ, IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Stable' (C : SSet.{u + 1}) : Prop :=
    let FiberSequence (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPullbackSquare σ
    let CofiberSequence (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ, IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) →
      (FiberSequence σ ↔ CofiberSequence σ)
  ∀ (C : SSet.{u}) [C.Quasicategory] (κ : Cardinal.{v}), κ.IsRegular → Stable C →
    (indObjects C κ : SSet.{u + 1}).Quasicategory ∧ Stable' (indObjects C κ : SSet.{u + 1})
