module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import Mathlib.CategoryTheory.Triangulated.Triangulated

open CategoryTheory CategoryTheory.Pretriangulated MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.2.1.4 (p. 38). The source defines a t-structure on a stable
quasicategory `C` as a t-structure on the triangulated category `hC`, and `C≥n`, `C≤n` as the full
subcategories of `C` on the objects of `(hC)≥n`, `(hC)≤n`. Here the conditions are written directly
on `C`, and the statement proves that this gives the same notion.

`P` and `Q` are classes of objects, read as `C≥0` and `C≤0`. `Suspension x y` says that `y` is the
last vertex of a pushout square with first vertex `x` and two zero objects between them, so `y` is a
model of `x[1]`. An object is in `shift P n`, the printed `C≥n`, when it is the term `s n` of a
family `s` of objects indexed by the integers in which each term is a suspension of the one before
and `s 0` is in `P`. The same holds for `shift Q n` and `C≤n`. `IsTStructure P Q` lists the
conditions of 1.2.1.1. The two classes are closed under isomorphism in `hC`. (1) There is only one
map in `hC` from an object of `C≥0` to an object of `C≤0[-1]`, which is then the zero map. (2)
`C≥0[1]` lies in `C≥0`, and `C≤0[-1]` lies in `C≤0`. (3) Every object is the middle term of a fiber
sequence in `C` with first term in `C≥0` and last term in `C≤0[-1]`.

The triangulated structure on `hC` is Theorem 1.1.2.14. That is a separate item, and its structure
is not constructed here. Instead the comparison holds for every triangulated structure on `hC` with
two properties of the printed one. A suspension of `x` is isomorphic to `x⟦1⟧`, and two maps `x ⟶ y
⟶ z` extend to a distinguished triangle exactly when they are represented by a fiber sequence in
`C`. The first property follows from the second and is kept for convenience. Nothing is assumed
about the third map of a triangle.

The first clause says that `IsTStructure P Q` holds exactly when `P` and `Q` are the two halves of a
Mathlib t-structure on `hC`. Mathlib uses cohomological indexing, so its `le 0` is `(hC)≥0` and its
`ge 0` is `(hC)≤0`. The second clause says that for every `n` the full subcategories of `C` on
`shift P n` and `shift Q n` have as objects exactly those of the shifts by `n` in `hC`. -/
@[expose] public def HASpec.stableTStructure : Prop :=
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
    ∀ [Preadditive C.HomotopyCategory] [Limits.HasZeroObject C.HomotopyCategory]
      [HasShift C.HomotopyCategory ℤ] [∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive]
      [Pretriangulated C.HomotopyCategory] [IsTriangulated C.HomotopyCategory],
      (∀ x y : C _⦋0⦌, Suspension x y →
        Nonempty (SSet.HomotopyCategory.mk y ≅ (SSet.HomotopyCategory.mk x)⟦(1 : ℤ)⟧)) →
      (∀ (x y z : C _⦋0⦌) (f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y)
        (g : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk z),
        (∃ h, Triangle.mk f g h ∈ distTriang C.HomotopyCategory) ↔
          ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (a : SSet.Edge x y) (b : SSet.Edge y z),
            FiberSequence σ ∧ SSet.yonedaEquiv (squareTopEdge σ) = a.edge ∧
              SSet.yonedaEquiv (squareRightEdge σ) = b.edge ∧
              SSet.HomotopyCategory.homMk a = f ∧ SSet.HomotopyCategory.homMk b = g) →
      (IsTStructure P Q ↔
        ∃ t : Triangulated.TStructure C.HomotopyCategory, t.le 0 = P ∧ t.ge 0 = Q) ∧
      ∀ t : Triangulated.TStructure C.HomotopyCategory, t.le 0 = P → t.ge 0 = Q →
        ∀ (n : ℤ) (x : C _⦋0⦌),
          (x ∈ (fullSubcategory C (shift P n)).obj (op ⦋0⦌) ↔
            (P.map (shiftFunctor C.HomotopyCategory n)) (SSet.HomotopyCategory.mk x)) ∧
          (x ∈ (fullSubcategory C (shift Q n)).obj (op ⦋0⦌) ↔
            (Q.map (shiftFunctor C.HomotopyCategory n)) (SSet.HomotopyCategory.mk x))
