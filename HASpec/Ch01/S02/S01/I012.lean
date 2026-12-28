module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Abelian.Basic

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero
  cylinderMappingFiber)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.2.1.12 (p. 40). Let `C` be a stable quasicategory with a t-structure,
and let `heart` be the full subcategory of 1.2.1.11 on the objects in `C≥0` and `C≤0`.

1. For `x` and `y` in the heart and `n > 0`, the homotopy group of degree `n` of the mapping space
   from `x` to `y` is trivial, at every base point, and `Ext (-n) x y` is trivial. The mapping space
   is the simplicial set of arrows with fixed ends. As in 1.1.2.17, `Ext (-n) x y` is the set of
   maps from `x[n]` to `y` in `hC`. The object `x[n]` is the term `s n` of a family of successive
   suspensions with `s 0 = x`. The source identifies the two groups. Here both have one element, so
   this needs no further statement.
2. The heart is equivalent to the nerve of its homotopy category. The equivalence is the canonical
   map, which is the unit of the adjunction between the homotopy category and the nerve.
3. The homotopy category of the heart is abelian. An abelian category in Mathlib carries a choice of
   an additive structure and of limits, so the statement says that such a choice exists. The
   additive structure is unique because there are finite products.

The last sentence of the source is about terminology.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`,
written directly on `C`, and `shift P n`, `shift Q n` are `C≥n`, `C≤n`. These are the conditions of
1.2.1.4, where they are compared with t-structures on the triangulated category `hC`. `Stable` lists
the conditions of 1.1.1.9. -/
@[expose] public def HASpec.heartAbelian : Prop :=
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
    let heart : C.Subcomplex := fullSubcategory C (P ⊓ Q)
    (∀ x ∈ heart.obj (op ⦋0⦌), ∀ y ∈ heart.obj (op ⦋0⦌), ∀ n : ℕ, 0 < n →
      (∀ o : (cylinderMappingFiber x y) _⦋0⦌,
        Subsingleton (SimplicialHomotopyGroup (cylinderMappingFiber x y) n o)) ∧
      ∀ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) → s 0 = x →
        Subsingleton (SSet.HomotopyCategory.mk (s n) ⟶ SSet.HomotopyCategory.mk y)) ∧
    SSet.categoricalEquivalences (nerveAdjunction.unit.app (heart : SSet.{u})) ∧
    Nonempty (Abelian (heart : SSet.{u}).HomotopyCategory)
