module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 1.2.1.6 (p. 38). Let `C` be a stable quasicategory with a t-structure.
Every `C≤n` is stable under all limits that exist in `C`, and every `C≥n` is stable under all
colimits that exist in `C`.

`C` need not have all limits, and the claim is about the limit diagrams that it has. Take any
simplicial set `K` and any limit diagram in `C` on the cone over `K`. If the diagram sends `K` into
`C≤n`, then it sends the whole cone into `C≤n`. Since the subcategory is full, this says that the
limit object lies in `C≤n`. The limit is formed in `C`. There is no bound on `K` other than the
universe of `C`. The case of colimits and `C≥n` is dual.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`,
written directly on `C`, and `shift P n`, `shift Q n` are `C≥n`, `C≤n`. These are the conditions of
1.2.1.4, where they are compared with t-structures on the triangulated category `hC`. `Stable` lists
the conditions of 1.1.1.9. -/
@[expose] public def HASpec.tStructureClosure : Prop :=
  let vertex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{u}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {C : SSet.{u}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X ↦
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
      P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
  let IsTStructure {C : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (SSet.HomotopyCategory.mk (vertex σ 0 0)) ∧
      shift Q (-1) (SSet.HomotopyCategory.mk (vertex σ 1 1))
  ∀ (C : SSet.{u}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q → ∀ (n : ℤ) (K : SSet.{u}),
      (∀ p : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C, IsLimitDiagram p →
        SSet.Subcomplex.range (simplicialJoinInr Δ[0] K ≫ p) ≤ fullSubcategory C (shift Q n) →
        SSet.Subcomplex.range p ≤ fullSubcategory C (shift Q n)) ∧
      ∀ p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, IsColimitDiagram p →
        SSet.Subcomplex.range (simplicialJoinInl K Δ[0] ≫ p) ≤ fullSubcategory C (shift P n) →
        SSet.Subcomplex.range p ≤ fullSubcategory C (shift P n)
