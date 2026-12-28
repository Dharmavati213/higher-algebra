module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareRightEdge)
open CartesianMonoidalCategory (lift)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.1.2.11 (p. 26). Let `C` be a pointed quasicategory in which every
arrow is the top edge of a pushout square with a zero object at the vertex 01. This is the
condition that `C` admits cofibers.

The object `X[1]` is given by a suspension square `σ` from `X` to `S`, as in 1.1.2.10. For the
suspension functor of a section `s`, take the square `s X`. `Classifies X σ τ θ` says that some map
of squares from `σ` to `τ` is constant at `X` at the vertex 00 and is an edge in the class `θ` at
the vertex 11.

`Distinguished σ f g h` is the printed definition. The printed diagram has two rows and three
columns. Here the column is the first coordinate, as for squares in the library, so its shape is
`Δ[2] ⊗ Δ[1]`. `Rectangle` holds conditions (i) and (ii). Condition (iii) is the first two clauses
with `Represents`. In (iv), `k` is the class of the lower right arrow `Z ⟶ W` and `θ` is the map
from `X[1]` to `W` classified by the outer rectangle. Since `θ` is invertible, `h ≫ θ = k` says
that `h` is `k` followed by the inverse of `θ`.

The claims are additions that check the definition.
1. The outer rectangle classifies exactly one `θ`, and this `θ` is an isomorphism. So (iv) makes
   sense and determines `h`.
2. The notion does not depend on the suspension square, up to the canonical isomorphism between two
   choices of `X[1]`.
3. Every map `f` in the homotopy category is the first map of a distinguished triangle. This does
   not need the suspension functor to be an equivalence. -/
@[expose] public def HASpec.distinguishedTriangle : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    (∀ a : Δ[1] ⟶ C, ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsZero C (ρ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare ρ ∧
        squareTopEdge ρ = a) →
    let Square := (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C
    let vertex (τ : Square) (i j : Fin 2) : C _⦋0⦌ := τ.app (op ⦋0⦌) (squareShapeVertex i j)
    let SuspensionSquare (X S : C _⦋0⦌) (σ : Square) : Prop :=
      vertex σ 0 0 = X ∧ vertex σ 1 1 = S ∧
        IsZero C (vertex σ 1 0) ∧ IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
    let Represents {A B : C _⦋0⦌} (a : (Δ[1] : SSet.{u}) ⟶ C) (f : mk A ⟶ mk B) : Prop :=
      ∃ e : SSet.Edge A B, SSet.yonedaEquiv.symm e.edge = a ∧ homMk e = f
    let Classifies (X : C _⦋0⦌) {S B : C _⦋0⦌} (σ τ : Square) (θ : mk S ⟶ mk B) : Prop :=
      ∃ N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ N = σ ∧ SSet.ι₁ ≫ N = τ ∧
        lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N = SSet.const X ∧
          Represents (lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N) θ
    let Rectangle (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (vertex (rightSquareInclusion ≫ P) 1 0) ∧
        IsZero C (vertex (leftSquareInclusion ≫ P) 0 1) ∧
          IsPushoutSquare (leftSquareInclusion ≫ P) ∧ IsPushoutSquare (rightSquareInclusion ≫ P)
    let Distinguished {X Y Z S : C _⦋0⦌} (σ : Square)
        (f : mk X ⟶ mk Y) (g : mk Y ⟶ mk Z) (h : mk Z ⟶ mk S) : Prop :=
      ∃ (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (W : C _⦋0⦌) (k : mk Z ⟶ mk W) (θ : mk S ⟶ mk W),
        Rectangle P ∧ Represents (squareTopEdge (leftSquareInclusion ≫ P)) f ∧
          Represents (squareRightEdge (leftSquareInclusion ≫ P)) g ∧
            Represents (squareBottomEdge (rightSquareInclusion ≫ P)) k ∧
              Classifies X σ (outerSquareInclusion ≫ P) θ ∧ h ≫ θ = k
    ∀ (X S : C _⦋0⦌) (σ : Square), SuspensionSquare X S σ →
      (∀ P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C, Rectangle P →
        vertex (outerSquareInclusion ≫ P) 0 0 = X →
          ∃ θ : mk S ≅ mk (vertex (outerSquareInclusion ≫ P) 1 1),
            ∀ θ' : mk S ⟶ mk (vertex (outerSquareInclusion ≫ P) 1 1),
              Classifies X σ (outerSquareInclusion ≫ P) θ' ↔ θ' = θ.hom) ∧
      (∀ (S' : C _⦋0⦌) (σ' : Square), SuspensionSquare X S' σ' →
        ∃ i : mk S ≅ mk S', Classifies X σ σ' i.hom ∧
          ∀ (Y Z : C _⦋0⦌) (f : mk X ⟶ mk Y) (g : mk Y ⟶ mk Z) (h : mk Z ⟶ mk S),
            Distinguished σ f g h ↔ Distinguished σ' f g (h ≫ i.hom)) ∧
      ∀ (Y : C _⦋0⦌) (f : mk X ⟶ mk Y),
        ∃ (Z : C _⦋0⦌) (g : mk Y ⟶ mk Z) (h : mk Z ⟶ mk S), Distinguished σ f g h
