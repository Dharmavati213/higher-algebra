module

public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CoherentSquareLimits
public import LeanFormalizations.Quasicategories.FiberSquares

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
  (IsPointed IsZero squareConeEquiv squareCoconeEquiv IsFiberSquare IsCofiberSquare)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.1.1.6 (p. 19). A fiber of g is a fiber
sequence with right edge g. A cofiber of g is a cofiber sequence with top
edge g. Each edge equality fixes both endpoints of the morphism. -/
@[expose] public def HASpec.fixedEdgeFibers : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    ∀ (g : (Δ[1] : SSet.{u}) ⟶ C) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      let triangle := IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))
      let s := horn22LeftConeIsoSquare.hom ≫ σ
      let cone := squareConeEquiv C s
      let cocone := squareCoconeEquiv C s
      ((triangle ∧ IsPullbackSquare σ) ∧ StronglySaturatedClasses.squareRightEdge σ = g ↔
        IsFiberSquare cone.1 cone.2 ∧ horn₂₂.ι₀₂ ≫ cone.1 = g) ∧
      ((triangle ∧ IsPushoutSquare σ) ∧ StronglySaturatedClasses.squareTopEdge σ = g ↔
        IsCofiberSquare cocone.1 cocone.2 ∧ horn₂₀.ι₀₁ ≫ cocone.1 = g)
