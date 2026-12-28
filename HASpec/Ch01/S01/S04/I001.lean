module

public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.1.4.1 (pp. 33–34). Let `F` be a functor between stable
quasicategories. The first clause is the printed statement. It says that the following are
equivalent:
(1) `F` is left exact, so it carries limit cones over finite simplicial sets to limit cones;
(2) `F` is right exact, so it carries colimit cones over finite simplicial sets to colimit cones;
(3) `F` is exact.

The local predicate `Exact` is the definition in the text before the proposition. It asks that `F`
carries zero objects to zero objects and fiber sequences to fiber sequences. The predicate `Stable`
lists the three conditions of 1.1.1.9. As in 1.1.1.4, a triangle is a square with a zero object at
the vertex 01.

The second clause is an addition. It says that (1) and (2) agree with left and right exactness in
the sense of Higher Topos Theory 5.3.2, which is defined with cofiltered left fibrations and
filtered right fibrations. -/
@[expose] public def HASpec.exactFunctor : Prop :=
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
  let LeftExact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ F)
  let RightExact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C),
      IsColimitDiagram c → IsColimitDiagram (c ≫ F)
  ∀ (C C' : SSet.{u}) [C.Quasicategory] [C'.Quasicategory], Stable C → Stable C' →
    ∀ F : C ⟶ C',
      [LeftExact F, RightExact F, Exact F].TFAE ∧
      (LeftExact F ↔ IsLeftExact F) ∧ (RightExact F ↔ IsRightExact F)
