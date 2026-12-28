module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Limits.HasLimits

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open SSet.HomotopyCategory (mk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v w

/-- Higher Algebra, Definition 1.2.2.12 (p. 52). A quasicategory admits sequential colimits if
every diagram indexed by the nerve of the natural numbers has a colimit. If `C` is stable and
admits them, a t-structure on `C` is compatible with sequential colimits if `C≤0` is closed under
the colimits of such diagrams.

`Admits` and `Compatible` are these two printed conditions. `ω` is the nerve of the natural numbers
and `simplicialRightCone ω` is the cone on it. The class `Q` is `C≤0`, and `Compatible Q` says that
the cone point of every colimit diagram in `C` lies in `Q` if the diagram on `ω` has all its
objects in `Q`. The statement compares the two conditions with other notions.

1. `C` admits sequential colimits if and only if every diagram indexed by the nerve of `ℤ` has a
   colimit. This is the shape of a filtered object.
2. The nerve of an ordinary category `A` admits sequential colimits if and only if `A` has colimits
   of functors from `ℕ` in the ordinary sense.
3. Let `C` be stable with a t-structure, and let it admit sequential colimits. Compatibility is the
   library's closure of `Q` under colimits of shape `ω`. It is enough to test one colimit diagram
   for each diagram in `C≤0`. It is equivalent to the same condition for every `C≤n`. The
   quasicategory `C≤0` always admits sequential colimits, and the t-structure is compatible if and
   only if the inclusion of `C≤0` in `C` preserves them.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure, and
`shift Q n` is `C≤n`. These conditions and `Stable` are those of 1.2.1.4 and 1.1.1.9. -/
@[expose] public def HASpec.sequentialColimitCompatible : Prop :=
  let vertex {C : SSet.{max w v}} (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{max w v}} (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{max w v}} (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{max w v}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {C : SSet.{max w v}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {C : SSet.{max w v}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X ↦
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧ P (mk (s 0)) ∧ mk (s n) = X
  let IsTStructure {C : SSet.{max w v}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (mk (vertex σ 0 0)) ∧ shift Q (-1) (mk (vertex σ 1 1))
  let ω : SSet.{max w v} := nerve (ULift.{max w v} ℕ)
  let Admits (D : SSet.{max w v}) : Prop := ∀ p : ω ⟶ D, ∃ q : simplicialRightCone ω ⟶ D,
    simplicialRightConeDiagram.app ω ≫ q = p ∧ IsColimitDiagram q
  let Preserves {D D' : SSet.{max w v}} (f : D ⟶ D') : Prop :=
    ∀ q : simplicialRightCone ω ⟶ D, IsColimitDiagram q → IsColimitDiagram (q ≫ f)
  let Compatible {C : SSet.{max w v}} (Q : ObjectProperty C.HomotopyCategory) : Prop :=
    ∀ q : simplicialRightCone ω ⟶ C, IsColimitDiagram q →
      (∀ k : ω _⦋0⦌, Q (mk ((simplicialRightConeDiagram.app ω ≫ q).app _ k))) →
        Q (mk (colimitConeApex q))
  ∀ (C : SSet.{max w v}) [C.Quasicategory],
    (Admits C ↔ ∀ p : nerve (ULift.{max w v} ℤ) ⟶ C,
      ∃ q : simplicialRightCone (nerve (ULift.{max w v} ℤ)) ⟶ C,
        simplicialRightConeDiagram.app _ ≫ q = p ∧ IsColimitDiagram q) ∧
    (∀ (A : Type w) [Category.{v} A], Admits (nerve A) ↔ HasColimitsOfShape ℕ A) ∧
    (Stable C → Admits C → ∀ P Q : ObjectProperty C.HomotopyCategory, IsTStructure P Q →
      let below : C.Subcomplex := fullSubcategory C (shift Q 0)
      (Compatible Q ↔ StableUnderColimitsOfShape Q ω) ∧
      (Compatible Q ↔ ∀ p : ω ⟶ C, (∀ k : ω _⦋0⦌, Q (mk (p.app _ k))) →
        ∃ q : simplicialRightCone ω ⟶ C, simplicialRightConeDiagram.app ω ≫ q = p ∧
          IsColimitDiagram q ∧ Q (mk (colimitConeApex q))) ∧
      (Compatible Q ↔ ∀ n : ℤ, Compatible (shift Q n)) ∧
      Admits below ∧ (Compatible Q ↔ Preserves below.ι))
