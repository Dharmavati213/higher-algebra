module

public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Theorem 1.1.4.4 (p. 35). Let `CatEx` be the subcategory of the ∞-category of
small ∞-categories whose objects are the stable ∞-categories and whose morphisms are the exact
functors. Then `CatEx` has all small limits, and the inclusion preserves them.

The ∞-category of small ∞-categories is `catInfinity.{u}`. Its vertices are the quasicategories
`C : SSet.{u}`, by `catInfinity.vertexEquiv`. Its edges from `C` to `D` are the maps of simplicial
sets `C ⟶ D`, by `catInfinity.edgeEquiv`. The library construction `catInfinitySubcategory` takes
the simplices all of whose vertices satisfy the first condition and all of whose edges satisfy the
second one. So `Stable` and `Exact` below are conditions on actual quasicategories and on actual
functors. `Stable` lists the three conditions of 1.1.1.9. `Exact` is the definition in the text
before 1.1.4.1.

The clauses are:
(1) `CatEx` is an ∞-category, as the text before 1.1.4.2 says;
(2) every small diagram `p` in `CatEx` extends to a limit cone in `CatEx`;
(3) a small cone in `CatEx` is a limit cone if and only if its image in `catInfinity` is one.
The forward direction of (3) is the printed claim that the inclusion preserves small limits. The
other direction is an addition: the inclusion also reflects small limits.

The simplicial set `catInfinity.{u}` lives one universe above its objects. A diagram is indexed by
any simplicial set `K` there whose sets of simplices are `u`-small. So small has the same meaning
for the objects and for the diagrams. -/
@[expose] public def HASpec.stableCategoriesLimits : Prop :=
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
  let CatEx : catInfinity.{u}.Subcomplex :=
    catInfinitySubcategory (fun C ↦ Stable C.1) (fun _ _ F ↦ Exact F)
  (CatEx : SSet.{u + 1}).Quasicategory ∧
  ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K],
    (∀ p : K ⟶ (CatEx : SSet.{u + 1}),
      ∃ c : simplicialLeftCone K ⟶ (CatEx : SSet.{u + 1}),
        simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c) ∧
    ∀ c : simplicialLeftCone K ⟶ (CatEx : SSet.{u + 1}),
      IsLimitDiagram c ↔ IsLimitDiagram (c ≫ CatEx.ι)
