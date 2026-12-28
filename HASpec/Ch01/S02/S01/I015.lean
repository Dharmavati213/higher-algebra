module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Triangulated.Subcategory

open CategoryTheory CategoryTheory.Pretriangulated MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.2.1.15 (p. 42). Let `C` be a stable quasicategory. A full
subcategory `C'` of `C` is closed under extensions if for every fiber sequence `X ⟶ Y ⟶ Z` in `C`
with `X` and `Z` in `C'`, the object `Y` is in `C'`.

A full subcategory is given by the class `P` of its objects, and `C'` is `fullSubcategory C P`. The
class `P` need not be closed under equivalence. A fiber sequence is a pullback square `σ` with a
zero object at the vertex 01, and `X`, `Y`, `Z` are the vertices 00, 10, 11. `Stable` lists the
conditions of 1.1.1.9. `ClosedUnderExtensions P` is the printed condition.

The claim is not printed in this item. It compares the printed condition with the usual one for
the triangulated category `hC`. The triangulated structure on `hC` is Theorem 1.1.2.14 and is not
constructed here. The comparison holds for every triangulated structure on `hC` in which two maps
`x ⟶ y ⟶ z` extend to a distinguished triangle exactly when they are represented by a fiber
sequence in `C`. First, `P` is closed under extensions exactly when the middle object of a
distinguished triangle is in `P` as soon as the two other objects are. Second, if `P` is closed
under isomorphism in `hC`, this is the Mathlib notion `IsTriangulatedClosed₂`. That notion only asks
for the middle object up to isomorphism, so it can be weaker when `P` is not closed under
isomorphism. -/
@[expose] public def HASpec.closedUnderExtensions : Prop :=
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
  let ClosedUnderExtensions {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) : Prop :=
    let C' : C.Subcomplex := fullSubcategory C P
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ →
      vertex σ 0 0 ∈ C'.obj (op ⦋0⦌) → vertex σ 1 1 ∈ C'.obj (op ⦋0⦌) →
        vertex σ 1 0 ∈ C'.obj (op ⦋0⦌)
  ∀ (C : SSet.{u}) [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory), Stable C →
    ∀ [Preadditive C.HomotopyCategory] [Limits.HasZeroObject C.HomotopyCategory]
      [HasShift C.HomotopyCategory ℤ] [∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive]
      [Pretriangulated C.HomotopyCategory],
      (∀ (x y z : C _⦋0⦌) (f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y)
        (g : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk z),
        (∃ h, Triangle.mk f g h ∈ distTriang C.HomotopyCategory) ↔
          ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (a : SSet.Edge x y) (b : SSet.Edge y z),
            FiberSequence σ ∧ SSet.yonedaEquiv (squareTopEdge σ) = a.edge ∧
              SSet.yonedaEquiv (squareRightEdge σ) = b.edge ∧
              SSet.HomotopyCategory.homMk a = f ∧ SSet.HomotopyCategory.homMk b = g) →
      (ClosedUnderExtensions P ↔ ∀ T ∈ distTriang C.HomotopyCategory,
        P T.obj₁ → P T.obj₃ → P T.obj₂) ∧
      (P.IsClosedUnderIsomorphisms → (ClosedUnderExtensions P ↔ P.IsTriangulatedClosed₂))
