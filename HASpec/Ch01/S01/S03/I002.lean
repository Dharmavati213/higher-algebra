module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.1.3.2 (p. 30). Let `C` be a stable quasicategory and `C₀` the full
subcategory on a collection `P` of objects. The printed conditions are `HasZero`, `ClosedFib` and
`ClosedCof`: some zero object of `C` lies in `C₀`, and for every fiber (cofiber) sequence of `C`
whose given edge lies in `C₀`, the fiber (cofiber) lies in `C₀`. A full subcategory with these
three properties is what the source calls a stable subcategory. The first clause is the printed
claim, that `C₀` is then itself a stable quasicategory. `Stable` lists the conditions of 1.1.1.9.

Closure under equivalences is not assumed. The other two clauses are additions that explain this.
1. Every choice of a fiber counts in `ClosedFib`. If `C₀` contains a zero object, then `ClosedFib`
   says exactly that `C₀` is closed under equivalences and that each edge of `C₀` has at least one
   fiber in `C₀`. The same holds for cofibers.
2. One fiber and one cofiber in `C₀` for each edge of `C₀` are enough for `C₀` to be stable. -/
@[expose] public def HASpec.stableSubcategory : Prop :=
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
  let vertex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  ∀ (C : SSet.{u}) [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory), Stable C →
    let C₀ : C.Subcomplex := HigherToposTheory.fullSubcategory C P
    let Mem (x : C _⦋0⦌) : Prop := x ∈ C₀.obj (op ⦋0⦌)
    let HasZero : Prop := ∃ z, IsZero C z ∧ Mem z
    let ClosedFib : Prop := ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ →
      Mem (vertex σ 1 0) → Mem (vertex σ 1 1) → Mem (vertex σ 0 0)
    let ClosedCof : Prop := ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, CofiberSequence σ →
      Mem (vertex σ 0 0) → Mem (vertex σ 1 0) → Mem (vertex σ 1 1)
    let ClosedEquiv : Prop := ∀ x y : C _⦋0⦌,
      Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) → Mem x → Mem y
    let SomeFib : Prop := ∀ f : Δ[1] ⟶ C, SSet.Subcomplex.range f ≤ C₀ →
      ∃ σ, FiberSequence σ ∧ squareRightEdge σ = f ∧ Mem (vertex σ 0 0)
    let SomeCof : Prop := ∀ f : Δ[1] ⟶ C, SSet.Subcomplex.range f ≤ C₀ →
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f ∧ Mem (vertex σ 1 1)
    (HasZero → ClosedFib → ClosedCof →
      (C₀ : SSet.{u}).Quasicategory ∧ Stable (C₀ : SSet.{u})) ∧
    (HasZero → (ClosedFib ↔ ClosedEquiv ∧ SomeFib) ∧ (ClosedCof ↔ ClosedEquiv ∧ SomeCof)) ∧
    (HasZero → SomeFib → SomeCof → Stable (C₀ : SSet.{u}))
