module

public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CoherentSquareLimits
public import LeanFormalizations.Quasicategories.FiberSquares

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories
  (IsPointed IsZero squareConeEquiv squareCoconeEquiv IsFiberSquare IsCofiberSquare)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.1.1.4 (p. 18). A triangle has a zero object at
the lower left. On this same square, pullback and pushout give the fiber
and cofiber sequence tests, respectively. -/
@[expose] public def HASpec.triangleSequences : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    ∀ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      let triangle := IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))
      let s := horn22LeftConeIsoSquare.hom ≫ σ
      let cone := squareConeEquiv C s
      let cocone := squareCoconeEquiv C s
      (triangle ↔ IsZero C (cone.1.app (op ⦋0⦌) (SSet.horn.const 0 2 1 (op ⦋0⦌)))) ∧
      (triangle ↔ IsZero C (cocone.1.app (op ⦋0⦌) (SSet.horn.const 0 0 2 (op ⦋0⦌)))) ∧
      (triangle ∧ IsPullbackSquare σ ↔ IsFiberSquare cone.1 cone.2) ∧
      (triangle ∧ IsPushoutSquare σ ↔ IsCofiberSquare cocone.1 cocone.2)
