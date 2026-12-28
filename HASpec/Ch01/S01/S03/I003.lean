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

/-- Higher Algebra, Lemma 1.1.3.3 (p. 30). Let `C` be a stable quasicategory and `C'` the full
subcategory on a collection `P` of objects. Suppose that `C'` is stable under cofibers and under
translations. Then `C'` is a stable subcategory in the sense of 1.1.3.2.

Translations are the functors `X ↦ X[n]` of 1.1.2.7 for all integers `n`. They are the powers of
the suspension for `n ≥ 0` and of the loop functor for `n ≤ 0`, so closure under all of them means
closure under suspension and loops. The proof in the source uses `n = -1`. As in 1.1.2.5, `X[1]` is
the last vertex of a pushout square with first vertex `X` and two zero objects between them, and
`X[-1]` is the first vertex of such a pullback square with last vertex `X`. All choices count.

The empty full subcategory satisfies both hypotheses and contains no zero object, so read
literally the lemma fails for it. The statement adds no hypothesis and makes the exception visible.
In all cases `C'` is stable under fibers, which is the part proved in the source. It is a stable
subcategory exactly when it has an object, and then it is itself a stable quasicategory. -/
@[expose] public def HASpec.subcategoryStable : Prop :=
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
    let C' : C.Subcomplex := HigherToposTheory.fullSubcategory C P
    let Mem (x : C _⦋0⦌) : Prop := x ∈ C'.obj (op ⦋0⦌)
    let HasZero : Prop := ∃ z, IsZero C z ∧ Mem z
    let ClosedFib : Prop := ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ →
      Mem (vertex σ 1 0) → Mem (vertex σ 1 1) → Mem (vertex σ 0 0)
    let ClosedCof : Prop := ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, CofiberSequence σ →
      Mem (vertex σ 0 0) → Mem (vertex σ 1 0) → Mem (vertex σ 1 1)
    let ClosedSuspension : Prop := ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, CofiberSequence σ →
      IsZero C (vertex σ 1 0) → Mem (vertex σ 0 0) → Mem (vertex σ 1 1)
    let ClosedLoop : Prop := ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ →
      IsZero C (vertex σ 1 0) → Mem (vertex σ 1 1) → Mem (vertex σ 0 0)
    ClosedCof → ClosedSuspension → ClosedLoop →
      ClosedFib ∧
      ((∃ x, Mem x) ↔ HasZero ∧ ClosedFib ∧ ClosedCof) ∧
      ((∃ x, Mem x) → (C' : SSet.{u}).Quasicategory ∧ Stable (C' : SSet.{u}))
