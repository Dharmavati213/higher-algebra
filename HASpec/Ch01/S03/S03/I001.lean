module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import Mathlib.CategoryTheory.Triangulated.Triangulated

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
  HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 1.3.3.1 (p. 97). Let `C` and `D` be stable ∞-categories with
t-structures. A functor `F` from `C` to `D` is right t-exact if it is exact and carries `C≥0` into
`D≥0`. It is left t-exact if it is exact and carries `C≤0` into `D≤0`.

`RightTExact` and `LeftTExact` are the printed conditions. `Exact` is the definition in the text
before Proposition 1.1.4.1. The functor carries zero objects to zero objects and fiber sequences to
fiber sequences. `Carries F P P'` says that `F` restricts to a functor between the full
subcategories on `P` and on `P'`.

Mathlib has the classes `Functor.RightTExact` and `Functor.LeftTExact`, for triangulated functors
between triangulated categories with t-structures. They need a commutation of the functor with the
shifts, which is not constructed here. For such a functor they are the conditions on `t.le` and
`t.ge` in the last point below. The statement compares the printed conditions with the following
ones.
* Right t-exact means that `F` is exact and that its functor on homotopy categories sends objects of
  `P` to objects of `P'`. It is enough to look at objects, because the subcategories are full.
* Right t-exact also means that `F` preserves finite colimits and carries `C≥n` into `D≥n` for all
  integers `n`. The class `C≥n` is `shift P n`, as in Definition 1.2.1.4.
* For left t-exact functors the same holds with finite limits and the classes `C≤n`.
* Suppose that the homotopy categories have triangulated structures that are compatible with `C` and
  `D`, and that `t` and `t'` are Mathlib t-structures with the given halves. Then `F` is right
  t-exact if and only if it is exact and sends `t.le n` to `t'.le n` for all `n`. It is left t-exact
  if and only if it is exact and sends `t.ge n` to `t'.ge n` for all `n`. Mathlib uses cohomological
  indexing, so `t.le 0` is `C≥0`. `Compatible` lists the two properties of the triangulated
  structure used in the statement for Definition 1.2.1.4.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`.
This is Definition 1.2.1.4, written directly on `C`. `Stable` lists the conditions of Definition
1.1.1.9. `Suspension x y` says that `y` is a model of `x[1]`. -/
def tExactFunctors : Prop :=
  let vertex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) :
      C _⦋0⦌ := σ.app (.op ⦋0⦌) (squareShapeVertex i j)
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
      ObjectProperty C.HomotopyCategory := fun X =>
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
      P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
  let IsTStructure {C : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧
      vertex σ 1 0 = x ∧ P (SSet.HomotopyCategory.mk (vertex σ 0 0)) ∧
      shift Q (-1) (SSet.HomotopyCategory.mk (vertex σ 1 1))
  let Exact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (.op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
  let RightExact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C),
      IsColimitDiagram c → IsColimitDiagram (c ≫ F)
  let LeftExact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ F)
  let Carries {C D : SSet.{u}} (F : C ⟶ D) (P : ObjectProperty C.HomotopyCategory)
      (P' : ObjectProperty D.HomotopyCategory) : Prop :=
    ∃ G : (fullSubcategory C P : SSet.{u}) ⟶ fullSubcategory D P',
      G ≫ (fullSubcategory D P').ι = (fullSubcategory C P).ι ≫ F
  let RightTExact {C D : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
      (P' : ObjectProperty D.HomotopyCategory) (F : C ⟶ D) : Prop := Exact F ∧ Carries F P P'
  let LeftTExact {C D : SSet.{u}} (Q : ObjectProperty C.HomotopyCategory)
      (Q' : ObjectProperty D.HomotopyCategory) (F : C ⟶ D) : Prop := Exact F ∧ Carries F Q Q'
  let Compatible (C : SSet.{u}) [C.Quasicategory] [Preadditive C.HomotopyCategory]
      [HasZeroObject C.HomotopyCategory] [HasShift C.HomotopyCategory ℤ]
      [∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive]
      [Pretriangulated C.HomotopyCategory] : Prop :=
    (∀ x y : C _⦋0⦌, Suspension x y →
      Nonempty (SSet.HomotopyCategory.mk y ≅ (SSet.HomotopyCategory.mk x)⟦(1 : ℤ)⟧)) ∧
    ∀ (x y z : C _⦋0⦌) (f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y)
      (g : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk z),
      (∃ h, Triangle.mk f g h ∈ distTriang C.HomotopyCategory) ↔
        ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (a : SSet.Edge x y) (b : SSet.Edge y z),
          FiberSequence σ ∧ SSet.yonedaEquiv (squareTopEdge σ) = a.edge ∧
            SSet.yonedaEquiv (squareRightEdge σ) = b.edge ∧
            SSet.HomotopyCategory.homMk a = f ∧ SSet.HomotopyCategory.homMk b = g
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory)
    (P' Q' : ObjectProperty D.HomotopyCategory), Stable C → Stable D → IsTStructure P Q →
    IsTStructure P' Q' → ∀ F : C ⟶ D,
      [RightTExact P P' F,
        Exact F ∧ ∀ X, P X → P' ((SSet.mapHomotopyCategory F).obj X),
        RightExact F ∧ ∀ n : ℤ, Carries F (shift P n) (shift P' n)].TFAE ∧
      [LeftTExact Q Q' F,
        Exact F ∧ ∀ X, Q X → Q' ((SSet.mapHomotopyCategory F).obj X),
        LeftExact F ∧ ∀ n : ℤ, Carries F (shift Q n) (shift Q' n)].TFAE ∧
      ∀ [Preadditive C.HomotopyCategory] [HasZeroObject C.HomotopyCategory]
        [HasShift C.HomotopyCategory ℤ] [∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive]
        [Pretriangulated C.HomotopyCategory] [IsTriangulated C.HomotopyCategory]
        [Preadditive D.HomotopyCategory] [HasZeroObject D.HomotopyCategory]
        [HasShift D.HomotopyCategory ℤ] [∀ n : ℤ, (shiftFunctor D.HomotopyCategory n).Additive]
        [Pretriangulated D.HomotopyCategory] [IsTriangulated D.HomotopyCategory],
        Compatible C → Compatible D →
        ∀ (t : Triangulated.TStructure C.HomotopyCategory)
          (t' : Triangulated.TStructure D.HomotopyCategory),
          t.le 0 = P → t.ge 0 = Q → t'.le 0 = P' → t'.ge 0 = Q' →
          (RightTExact P P' F ↔ Exact F ∧
            ∀ n X, t.le n X → t'.le n ((SSet.mapHomotopyCategory F).obj X)) ∧
          (LeftTExact Q Q' F ↔ Exact F ∧
            ∀ n X, t.ge n X → t'.ge n ((SSet.mapHomotopyCategory F).obj X))

end HASpec
