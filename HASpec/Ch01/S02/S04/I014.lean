module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.2.4.14 (p. 73). Let `C` be a stable quasicategory and let `σ` be the
square `X' ⟶ X`, `Y' ⟶ Y` with vertical edges `f' : X' ⟶ Y'` and `f : X ⟶ Y`. The first coordinate
of `σ` is horizontal and the second is vertical, so `X' = σ 0 0`, `X = σ 1 0`, `Y' = σ 0 1` and
`Y = σ 1 1`. Then `σ` is a pullback square if and only if the induced map `cofib f' ⟶ cofib f` is
an equivalence.

The induced map is the one given by cofiber sequences. Read `σ` as a map from `f'` to `f` in the
quasicategory of arrows. A map of cofiber sequences over `σ` is a diagram `R` on
`Δ[1] ⊗ (Δ[1] ⊗ Δ[1])`. Its first coordinate is the horizontal one of `σ`. Its two ends are cofiber
sequences, and its restriction to their top edges is `σ`. So the ends are cofiber sequences of `f'`
and of `f`. The induced map is the edge of `R` between the two cofibers. By 1.1.1.7 such an `R` is
unique up to contractible choice. The first clause says that it exists, and the second clause holds
for every choice. The predicate `Stable` lists the three conditions of 1.1.1.9. -/
@[expose] public def HASpec.pullbackIffCofiberEquivalence : Prop :=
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
  -- the end of a family of squares at the vertex `i`
  let atEnd {C : SSet.{u}} (R : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) (i : Fin 2) :
      (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ R
  let IsCofiberMap {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
      (R : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) : Prop :=
    (∀ i, CofiberSequence (atEnd R i)) ∧ (Δ[1] : SSet.{u}) ◁ SSet.ι₀ ≫ R = σ
  let inducedMap {C : SSet.{u}} (R : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) :
      (Δ[1] : SSet.{u}) ⟶ C :=
    lift (𝟙 _) (SSet.const (squareShapeVertex 1 1)) ≫ R
  ∀ (C : SSet.{u}) [C.Quasicategory], Stable C → ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
    (∃ R, IsCofiberMap σ R) ∧
    ∀ R, IsCofiberMap σ R → (IsPullbackSquare σ ↔ IsEquivalenceEdge (inducedMap R))
