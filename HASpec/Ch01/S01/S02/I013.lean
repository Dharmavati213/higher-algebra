module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Preadditive.Biproducts

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open CartesianMonoidalCategory (lift)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.1.2.13 (p. 27). Let `C` be a stable quasicategory, in the sense of the
printed conditions of 1.1.1.9. Let `σ` be a suspension square from `X` to `S`, so that `S` is a
model of `X[1]`. The local predicates up to `Distinguished` are those of 1.1.2.11.

The printed diagram `Q` has three rows and two columns. The column is the first coordinate, as for
squares in the library, so its shape is `Δ[1] ⊗ Δ[2]`. The upper square, the lower square and the
outer square are its restrictions to the rows 0 and 1, the rows 1 and 2, and the rows 0 and 2. The
two inner squares are pushouts and the objects in the upper right and lower left corners are zero.
The maps `f`, `g`, `h` are the left edge `X ⟶ Y`, the middle edge `Y ⟶ Z` and the lower right edge
`Z ⟶ W`. The outer square classifies an isomorphism `θ` from `X[1]` to `W`, and `h' = h ≫ θ.inv`.
By 1.1.2.10 only one map is classified. The claim is that `f`, `g` and `h'` followed by `-𝟙` form a
distinguished triangle.

The source takes `-𝟙` in the group of maps from `X[1]` to itself, which is a fundamental group of a
mapping space. Here it is taken in the additive structure of the homotopy category. This structure
is unique because there are finite products. The first clause compares the inverses of the identity
in the two groups. It says that the transpose of `σ` classifies `-𝟙`, and by 1.1.2.10 the transpose
classifies the inverse of the identity in the fundamental group. -/
@[expose] public def HASpec.verticalTriangleDistinguished : Prop :=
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
    ∃ _ : Preadditive C.HomotopyCategory,
      ∀ (X S : C _⦋0⦌) (σ : Square), SuspensionSquare X S σ →
        Classifies X σ ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) (-𝟙 (mk S)) ∧
        ∀ (Q : (Δ[1] : SSet.{u}) ⊗ Δ[2] ⟶ C) (Y Z W : C _⦋0⦌)
          (f : mk X ⟶ mk Y) (g : mk Y ⟶ mk Z) (h : mk Z ⟶ mk W),
          let upper : Square := Δ[1] ◁ SSet.stdSimplex.δ 2 ≫ Q
          let lower : Square := Δ[1] ◁ SSet.stdSimplex.δ 0 ≫ Q
          let outer : Square := Δ[1] ◁ SSet.stdSimplex.δ 1 ≫ Q
          IsZero C (vertex upper 1 0) → IsZero C (vertex lower 0 1) →
            IsPushoutSquare upper → IsPushoutSquare lower →
              Represents (squareLeftEdge upper) f → Represents (squareBottomEdge upper) g →
                Represents (squareRightEdge lower) h →
                  ∃ θ : mk S ≅ mk W, Classifies X σ outer θ.hom ∧
                    Distinguished σ f g ((h ≫ θ.inv) ≫ (-𝟙 (mk S)))
