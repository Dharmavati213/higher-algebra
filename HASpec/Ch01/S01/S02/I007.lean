module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open SSet (mapHomotopyCategory)
open scoped Simplicial

universe u

/-- Higher Algebra, Notation 1.1.2.7 (p. 24). Let `C` be a stable quasicategory. The shift `X[n]`
is the `n`th power of the suspension functor for `0 ≤ n` and the `-n`th power of the loop functor
for `n ≤ 0`. The same notation is used for the induced functors on the homotopy category.

`Stable` is the printed Definition 1.1.1.9. The suspension and loop functors are those constructed
before Remark 1.1.2.6. A suspension square is a pushout square with zero objects at the vertices
10 and 01, and a loop square is a pullback square with zero objects there. A suspension section
`s` assigns to each object a suspension square which starts at that object, and the suspension
functor of `s` is its value at the vertex 11. A loop section `t` assigns to each object a loop
square which ends at that object, and the loop functor of `t` is its value at the vertex 00.

The notation makes sense because of the following claims, which hold for all sections.
1. Evaluation of suspension squares at 00 and of loop squares at 11 lifts against every
   monomorphism, so both maps are trivial fibrations. In particular sections exist, and any two are
   related by an equivalence over `C` which is unique in the same sense.
2. The two functors are inverse to one another, up to equivalence of functors.
3. Up to equivalence, the shift does not depend on the sections.

The source has 1 and 2 in the text before Remark 1.1.2.6, and 3 in the notation itself. The last
three clauses are additions. Shifts add up, for functors on `C` and for the induced functors on the
homotopy category, and the induced functors are equivalences. -/
@[expose] public def HASpec.shiftFunctors : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory],
    let Square := (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C
    let ZeroCorners (σ : Square) : Prop :=
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))
    let Stable : Prop :=
      IsPointed C ∧
      (∀ f : Δ[1] ⟶ C,
        (∃ σ : Square, IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPullbackSquare σ ∧
          squareRightEdge σ = f) ∧
        ∃ σ : Square, IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ ∧
          squareTopEdge σ = f) ∧
      ∀ σ : Square, IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) →
        (IsPullbackSquare σ ↔ IsPushoutSquare σ)
    let Squares : SSet.{u} := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
    let square (S : Squares _⦋0⦌) : Square := (SSet.functionSpaceVertexEquiv _ C).symm S
    let SuspensionFamily {B : SSet.{u}} (s : B ⟶ Squares) : Prop :=
      ∀ x : B _⦋0⦌, ZeroCorners (square (s.app _ x)) ∧ IsPushoutSquare (square (s.app _ x))
    let LoopFamily {B : SSet.{u}} (t : B ⟶ Squares) : Prop :=
      ∀ x : B _⦋0⦌, ZeroCorners (square (t.app _ x)) ∧ IsPullbackSquare (square (t.app _ x))
    let SuspensionSection (s : C ⟶ Squares) : Prop :=
      s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧ SuspensionFamily s
    let LoopSection (t : C ⟶ Squares) : Prop :=
      t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧ LoopFamily t
    let power (F : C ⟶ C) (n : ℕ) : C ⟶ C := (fun G ↦ G ≫ F)^[n] (𝟙 C)
    let shift (s t : C ⟶ Squares) (n : ℤ) : C ⟶ C :=
      if 0 ≤ n then power (s ≫ evalAtVertex (squareShapeVertex 1 1) C) n.toNat
      else power (t ≫ evalAtVertex (squareShapeVertex 0 0) C) (-n).toNat
    Stable →
      (∀ (A B : SSet.{u}) (i : A ⟶ B) [Mono i] (a : A ⟶ Squares) (b : B ⟶ C), SuspensionFamily a →
        a ≫ evalAtVertex (squareShapeVertex 0 0) C = i ≫ b →
        ∃ c : B ⟶ Squares, SuspensionFamily c ∧ i ≫ c = a ∧
          c ≫ evalAtVertex (squareShapeVertex 0 0) C = b) ∧
      (∀ (A B : SSet.{u}) (i : A ⟶ B) [Mono i] (a : A ⟶ Squares) (b : B ⟶ C), LoopFamily a →
        a ≫ evalAtVertex (squareShapeVertex 1 1) C = i ≫ b →
        ∃ c : B ⟶ Squares, LoopFamily c ∧ i ≫ c = a ∧
          c ≫ evalAtVertex (squareShapeVertex 1 1) C = b) ∧
      ∀ s t, SuspensionSection s → LoopSection t →
        (AreHomotopic (shift s t 1 ≫ shift s t (-1)) (𝟙 C) ∧
          AreHomotopic (shift s t (-1) ≫ shift s t 1) (𝟙 C)) ∧
        (∀ s' t', SuspensionSection s' → LoopSection t' →
          ∀ n, AreHomotopic (shift s t n) (shift s' t' n)) ∧
        (∀ m n, AreHomotopic (shift s t m ≫ shift s t n) (shift s t (m + n))) ∧
        (∀ m n, Nonempty (mapHomotopyCategory (shift s t m) ⋙ mapHomotopyCategory (shift s t n) ≅
          mapHomotopyCategory (shift s t (m + n)))) ∧
        ∀ n, (mapHomotopyCategory (shift s t n)).IsEquivalence
