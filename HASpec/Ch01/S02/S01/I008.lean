module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.2.1.8 (p. 38). Let `C` be a stable quasicategory with a t-structure,
and let `τle n` and `τge n` be any choice of the truncation functors `τ≤n` and `τ≥n` of 1.2.1.7. The
clauses are the claims of the remark, for all integers `n` and `m`.
1. Both `τ≤n` and `τ≥n` map `C≤m` to itself. Functors are followed by the inclusions in `C`, and the
   image of `C≤m` lies in `C≤m`.
2. If `m ≤ n`, then `τ≤n` restricted to `C≤m` is homotopic to the inclusion of `C≤m`.
3. If `n ≤ m`, then `C≤n` lies in `C≤m`. The image of `τ≤n` lies in `C≤n` by its type.
4. For every object `x` there is a fiber sequence `τ≥n x ⟶ x ⟶ τ≤n-1 x`.

A fiber sequence is a pullback square with a zero object at the vertex 01. Its two maps are the top
edge `a` and the right edge `b`. The source calls the second map `f` and does not describe either
map further. They come from the adjunctions. As an addition, the statement records their universal
properties in `hC`, which determine each map up to an automorphism of the truncated object.
Composition with `a` is a bijection on maps from any object of `C≥n`, and composition with `b` is a
bijection on maps to any object of `C≤n-1`.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`,
written directly on `C`, and `shift P n`, `shift Q n` are `C≥n`, `C≤n`. These are the conditions of
1.2.1.4, where they are compared with t-structures on the triangulated category `hC`. `Stable` lists
the conditions of 1.1.1.9. -/
@[expose] public def HASpec.truncationPreserves : Prop :=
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
    IsTStructure P Q →
    let below (n : ℤ) : C.Subcomplex := fullSubcategory C (shift Q n)
    let above (n : ℤ) : C.Subcomplex := fullSubcategory C (shift P n)
    ∀ (τle : ∀ n, C ⟶ below n) (τge : ∀ n, C ⟶ above n),
      (∀ n, IsQuasicategoryLeftAdjoint (τle n) (below n).ι) →
      (∀ n, IsQuasicategoryLeftAdjoint (above n).ι (τge n)) →
      (∀ n m : ℤ, SSet.Subcomplex.range ((below m).ι ≫ τle n ≫ (below n).ι) ≤ below m ∧
        SSet.Subcomplex.range ((below m).ι ≫ τge n ≫ (above n).ι) ≤ below m) ∧
      (∀ n m : ℤ, m ≤ n → AreHomotopic ((below m).ι ≫ τle n ≫ (below n).ι) (below m).ι) ∧
      (∀ n m : ℤ, n ≤ m → below n ≤ below m) ∧
      ∀ (n : ℤ) (x : C _⦋0⦌), ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
        (a : SSet.Edge ((τge n ≫ (above n).ι).app (op ⦋0⦌) x) x)
        (b : SSet.Edge x ((τle (n - 1) ≫ (below (n - 1)).ι).app (op ⦋0⦌) x)),
        FiberSequence σ ∧ SSet.yonedaEquiv (squareTopEdge σ) = a.edge ∧
          SSet.yonedaEquiv (squareRightEdge σ) = b.edge ∧
          (∀ Y, shift P n Y → Function.Bijective fun g : Y ⟶ SSet.HomotopyCategory.mk _ ↦
            g ≫ SSet.HomotopyCategory.homMk a) ∧
          ∀ Y, shift Q (n - 1) Y → Function.Bijective fun g : SSet.HomotopyCategory.mk _ ⟶ Y ↦
            SSet.HomotopyCategory.homMk b ≫ g
