module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.1.2.15 (p. 27). A quasicategory `C` is stable, in the sense of the
printed conditions of 1.1.1.9, exactly when the hypotheses of Theorem 1.1.2.14 hold. These are that
`C` is pointed, that every arrow is the top edge of a pushout square with a zero object at the
vertex 01, and that the suspension functor is an equivalence.

The suspension functor is given by a section `s` with values in suspension squares, as in 1.1.2.9,
and is its evaluation at the vertex 11.

The first clause says that a stable `C` satisfies the hypotheses. There is such a section, and the
suspension functor is a categorical equivalence for every choice of `s`. The first two hypotheses
are part of the definition of a stable quasicategory and are listed for completeness.

The second clause is the converse. It asks that the suspension functor is an equivalence for one
section `s`. The source refers for the converse to Corollary 1.4.2.27, which asks for finite
colimits where Theorem 1.1.2.14 asks for cofibers. -/
@[expose] public def HASpec.stableHomotopyCategoryTriangulated : Prop :=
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
  ∀ (C : SSet.{u}) [C.Quasicategory],
    let Cofibers : Prop := ∀ a : Δ[1] ⟶ C, ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsZero C (ρ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare ρ ∧
        squareTopEdge ρ = a
    let SuspensionSection (s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) : Prop :=
      s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
        ∀ x : C _⦋0⦌,
          let σ := (SSet.functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C).symm
            (s.app (op ⦋0⦌) x)
          IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
            IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ
    (Stable C →
      IsPointed C ∧ Cofibers ∧ (∃ s, SuspensionSection s) ∧
        ∀ s, SuspensionSection s →
          SSet.categoricalEquivalences (s ≫ evalAtVertex (squareShapeVertex 1 1) C)) ∧
      (IsPointed C → Cofibers → ∀ s, SuspensionSection s →
        SSet.categoricalEquivalences (s ≫ evalAtVertex (squareShapeVertex 1 1) C) → Stable C)
