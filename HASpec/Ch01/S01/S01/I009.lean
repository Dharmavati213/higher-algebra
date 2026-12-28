module

public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CoherentSquareLimits
public import LeanFormalizations.Quasicategories.FiberSquares

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories
  (CoherentSquare IsPointed IsZero squareConeEquiv squareCoconeEquiv IsFiberSquare IsCofiberSquare)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.1.1.9 (pp. 19–20). The local predicate `Stable` lists the three
printed conditions: there is a zero object, every morphism is the right edge of a fiber sequence
and the top edge of a cofiber sequence, and a triangle is a fiber sequence exactly when it is a
cofiber sequence. As in 1.1.1.4, a triangle is a square with a zero object at the vertex 01.

The claims about `Stable` are additions that check the definition.
1. It agrees with the same conditions for the fiber and cofiber squares of the shared library,
   which are limit cones on cospans and colimit cocones on spans.
2. It can be tested on the triangles through any one zero object.
3. It is invariant under equivalences of quasicategories.

The shared predicate `IsStableQuasicategory` asks for all pullbacks and pushouts instead. That it
agrees with the printed conditions belongs to Proposition 1.1.3.4 and is not claimed here. -/
@[expose] public def HASpec.stableCategory : Prop :=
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
    (Stable C ↔ IsPointed C ∧
      (∀ f : Δ[1] ⟶ C, (∃ p c, IsFiberSquare p c ∧ SSet.horn₂₂.ι₀₂ ≫ p = f) ∧
        ∃ p c, IsCofiberSquare p c ∧ SSet.horn₂₀.ι₀₁ ≫ p = f) ∧
      ∀ s : CoherentSquare C, IsFiberSquare (squareConeEquiv C s).1 (squareConeEquiv C s).2 ↔
        IsCofiberSquare (squareCoconeEquiv C s).1 (squareCoconeEquiv C s).2) ∧
    (∀ z : C _⦋0⦌, IsZero C z → (Stable C ↔
      (∀ f : Δ[1] ⟶ C, (∃ σ, corner σ = z ∧ IsPullbackSquare σ ∧ squareRightEdge σ = f) ∧
        ∃ σ, corner σ = z ∧ IsPushoutSquare σ ∧ squareTopEdge σ = f) ∧
      ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, corner σ = z →
        (IsPullbackSquare σ ↔ IsPushoutSquare σ))) ∧
    ∀ (D : SSet.{u}) [D.Quasicategory] (F : C ⟶ D), SSet.categoricalEquivalences F →
      (Stable C ↔ Stable D)
