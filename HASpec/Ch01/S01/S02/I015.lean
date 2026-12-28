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

/-- Higher Algebra, Remark 1.1.2.15 (p. 27). Let `C` be a stable quasicategory, in the sense of the
printed conditions of 1.1.1.9. Then the hypotheses of Theorem 1.1.2.14 hold: `C` is pointed, every
arrow is the top edge of a pushout square with a zero object at the vertex 01, and the suspension
functor is an equivalence. The suspension functor is given by a section `s` with values in
suspension squares, as in 1.1.2.9. There is such a section, and its evaluation at the vertex 11 is
a categorical equivalence for every choice of `s`.

The first two hypotheses are part of the definition of a stable quasicategory and are listed for
completeness. The source also says that these hypotheses imply stability. It proves this only in
Corollary 1.4.2.27, so that direction is not claimed here and belongs to that item. -/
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
  ∀ (C : SSet.{u}) [C.Quasicategory], Stable C →
    let SuspensionSection (s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) : Prop :=
      s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
        ∀ x : C _⦋0⦌,
          let σ := (SSet.functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C).symm
            (s.app (op ⦋0⦌) x)
          IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
            IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ
    IsPointed C ∧
      (∀ a : Δ[1] ⟶ C, ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
        IsZero C (ρ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare ρ ∧
          squareTopEdge ρ = a) ∧
      (∃ s, SuspensionSection s) ∧
      ∀ s, SuspensionSection s →
        SSet.categoricalEquivalences (s ≫ evalAtVertex (squareShapeVertex 1 1) C)
