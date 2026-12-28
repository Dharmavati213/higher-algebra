module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.2.4.13 (p. 73). Let `C` be a stable quasicategory and let `σ` be a
cube in `C`, that is, a map from the product of `n` copies of the interval `Δ[1]`. Then `σ` is a
colimit diagram if and only if it is a limit diagram. Every natural number `n` is allowed.

The source does not say how a cube is a cone. Let `Punctured n i` be the part of the cube without
the vertex whose coordinates are all `i`. It consists of the simplices that do not have this vertex.
The cube is the right cone on `Punctured n 1`, with the final vertex as cone point, and the left
cone on `Punctured n 0`, with the initial vertex as cone point. The first two clauses say that there
is exactly one isomorphism of each kind which is the inclusion on the punctured cube and sends the
cone point to the removed vertex. The last clause uses these isomorphisms.

For `n = 0` the punctured cubes are empty and the claim is that an object is initial exactly when it
is final. For `n = 1` both sides say that the edge `σ` is an equivalence. For `n = 2` they say that
`σ` is a pushout square and that `σ` is a pullback square.

The predicate `Stable` lists the three conditions of 1.1.1.9. -/
@[expose] public def HASpec.colimitCubeIffLimitCube : Prop :=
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
  -- the cube, the vertex with all coordinates `i`, and the cube without this vertex
  let Cube (n : ℕ) : SSet.{u} := ∏ᶜ fun _ : Fin n ↦ (Δ[1] : SSet.{u})
  let vertex (n : ℕ) (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Cube n :=
    Pi.lift fun _ ↦ SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)
  let Punctured (n : ℕ) (i : Fin 2) : (Cube n).Subcomplex :=
    HigherToposTheory.fullSubcategory (Cube n) fun x ↦
      SSet.HomotopyCategory.objEquiv x ≠ SSet.yonedaEquiv (vertex n i)
  let IsRightCone (n : ℕ) (e : simplicialJoin (Punctured n 1 : SSet.{u}) Δ[0] ≅ Cube n) : Prop :=
    simplicialJoinInl _ _ ≫ e.hom = (Punctured n 1).ι ∧ simplicialJoinInr _ _ ≫ e.hom = vertex n 1
  let IsLeftCone (n : ℕ) (e : simplicialJoin Δ[0] (Punctured n 0 : SSet.{u}) ≅ Cube n) : Prop :=
    simplicialJoinInr _ _ ≫ e.hom = (Punctured n 0).ι ∧ simplicialJoinInl _ _ ≫ e.hom = vertex n 0
  ∀ n : ℕ, (∃! e, IsRightCone n e) ∧ (∃! e, IsLeftCone n e) ∧
    ∀ (C : SSet.{u}) [C.Quasicategory], Stable C → ∀ σ : Cube n ⟶ C,
      ∀ e e', IsRightCone n e → IsLeftCone n e' →
        (IsColimitDiagram (e.hom ≫ σ) ↔ IsLimitDiagram (e'.hom ≫ σ))
