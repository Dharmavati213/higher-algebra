module

public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.CoproductDiagramLegs
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.1.3.5 (p. 32). Let `C` be a stable quasicategory. Then `C` has finite
products and finite coproducts, and the map from the coproduct to the product of two objects that is
given by the identity matrix is an equivalence.

The local predicate `Stable` lists the three conditions of 1.1.1.9. A coproduct of a family `x` of
objects is a colimit cone on the discrete diagram `x`, and a product is a limit cone. The families
are indexed by any finite set `A`. The printed pair of objects is the case of two elements.

The clauses are:
1. Every finite family has a product and a coproduct. The empty family is included.
2. The zero map exists between any two objects and is unique up to homotopy. `Zero e` says that the
   edge `e` is the long edge of a triangle whose middle vertex is a zero object.
3. Let `q` be a coproduct and `p` a product of the same family `x`, and let `M` be an identity
   matrix. Its diagonal entries are the identities and its other entries are zero maps. Then there
   is an edge `m` from the coproduct to the product with components `M`. It is unique up to
   homotopy, and every such `m` is an equivalence.

`Components m` says that `M j k` is the composite of the inclusion of `x j`, the edge `m` and the
projection to `x k`. This is a statement in `C` itself. For all `j` and `k` there is a simplex
`t j k` of dimension 3 with these three edges as its spine and `M j k` as its long edge. Its face
`σ j` depends only on `j` and its face `τ k` only on `k`. So these simplices form one diagram.

The book writes `X ⊕ Y` for either object. This is a notation, and clause 3 justifies it. -/
@[expose] public def HASpec.stableDirectSum : Prop :=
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
  ∀ (C : SSet.{u}) [C.Quasicategory], Stable C →
    let Zero {a b : C _⦋0⦌} (e : SSet.Edge a b) : Prop :=
      ∃ T : C _⦋2⦌, C.δ 1 T = e.edge ∧ IsZero C (C.δ 0 (C.δ 2 T))
    let Coproduct {A : Type u} (x : A → C _⦋0⦌)
        (q : simplicialRightCone (nerve (Discrete A)) ⟶ C) : Prop :=
      simplicialRightConeDiagram.app _ ≫ q = discreteDiagram x ∧ IsColimitDiagram q
    let Product {A : Type u} (x : A → C _⦋0⦌)
        (p : simplicialLeftCone (nerve (Discrete A)) ⟶ C) : Prop :=
      simplicialLeftConeDiagram.app _ ≫ p = discreteDiagram x ∧ IsLimitDiagram p
    (∀ (A : Type u) [Finite A] (x : A → C _⦋0⦌),
      (∃ p, Product x p) ∧ ∃ q, Coproduct x q) ∧
    (∀ a b : C _⦋0⦌, ∃ e : SSet.Edge a b, Zero e ∧ ∀ e', Zero e' → homMk e' = homMk e) ∧
    ∀ (A : Type u) [Finite A] (x : A → C _⦋0⦌) (q : simplicialRightCone (nerve (Discrete A)) ⟶ C)
      (p : simplicialLeftCone (nerve (Discrete A)) ⟶ C) (M : ∀ j k, SSet.Edge (x j) (x k)),
      Coproduct x q → Product x p → (∀ j, M j j = SSet.Edge.id (x j)) →
        (∀ j k, j ≠ k → Zero (M j k)) →
      let Components (m : SSet.Edge (colimitConeApex q) (limitConeApex p)) : Prop :=
        ∃ (σ τ : A → C _⦋2⦌) (t : A → A → C _⦋3⦌),
          (∀ j, C.δ 2 (σ j) = (colimitConeLeg q (discreteVertex j)).edge ∧
            C.δ 0 (σ j) = m.edge) ∧
          (∀ k, C.δ 2 (τ k) = m.edge ∧
            C.δ 0 (τ k) = (limitConeLeg p (discreteVertex k)).edge) ∧
          ∀ j k, C.δ 3 (t j k) = σ j ∧ C.δ 0 (t j k) = τ k ∧
            C.δ 1 (C.δ 1 (t j k)) = (M j k).edge
      (∃ m, Components m) ∧ (∀ m m', Components m → Components m' → homMk m = homMk m') ∧
        ∀ m, Components m → IsIso (homMk m)
