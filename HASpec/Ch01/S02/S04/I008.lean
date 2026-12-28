module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (Idem IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Warning 1.2.4.8 (p. 70). In a stable ∞-category every idempotent of the
homotopy category lifts to a coherent idempotent. This fails for general ∞-categories.

The predicate `IdempotentsLift C` makes the common condition precise. Let `x` be a vertex of `C` and
`e : x ⟶ x` a morphism in the homotopy category with `e ≫ e = e`. A lift is a diagram
`ρ : Idem ⟶ C`, as in Higher Topos Theory, Definition 4.4.5.4. Its value on the nondegenerate edge
`idemChainE 1` of `Idem` has to be an edge from `x` to `x` in the class `e`. So `ρ` has the given
object and the given morphism, with no isomorphism in between. For an ∞-category it does not
matter which edge in the class `e` is used.

1. If `C` is stable, then `IdempotentsLift C` holds. The predicate `Stable` lists the three
   conditions of 1.1.1.9.
2. In every universe there is an ∞-category for which it fails.
3. It fails for the ∞-category of spaces. This is the example that the source cites, Higher Topos
   Theory, Counterexample 4.4.5.19. In the cited example the object is the classifying space of the
   group of homeomorphisms of the unit interval that fix the endpoints, taken as a discrete group.
   The clause only asserts that some `x` and `e` exist. The spaces in this clause are the Kan
   complexes in the universe 0. They form a simplicial set in the universe 1, so the condition is
   written out again. -/
@[expose] public def HASpec.stableIdempotentLifting : Prop :=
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
  let IdempotentsLift (C : SSet.{u}) : Prop :=
    ∀ (x : C _⦋0⦌) (e : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk x), e ≫ e = e →
      ∃ (ρ : (Idem : SSet.{u}) ⟶ C) (f : SSet.Edge x x),
        SSet.HomotopyCategory.homMk f = e ∧ ρ.app (op ⦋1⦌) (idemChainE 1) = f.edge
  (∀ (C : SSet.{u}) [C.Quasicategory], Stable C → IdempotentsLift C) ∧
    (∃ (C : SSet.{u}) (_ : C.Quasicategory), ¬ IdempotentsLift C) ∧
    ∃ (x : spaces.{0} _⦋0⦌) (e : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk x),
      e ≫ e = e ∧ ¬ ∃ (ρ : (Idem : SSet.{1}) ⟶ spaces.{0}) (f : SSet.Edge x x),
        SSet.HomotopyCategory.homMk f = e ∧ ρ.app (op ⦋1⦌) (idemChainE 1) = f.edge
