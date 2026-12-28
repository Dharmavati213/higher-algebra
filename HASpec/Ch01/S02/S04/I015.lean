module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.2.4.15 (p. 74). Let `C` be a stable quasicategory and let `K` be any
simplicial set such that every diagram `K ⟶ C` has a colimit. Let `α` be a map from the product of
the right cone of `K` with `Δ[1]` to `C`, that is, a transformation between two diagrams on the
right cone of `K`. Then `α` is a colimit diagram if and only if the diagram `cofib α` on the right
cone of `K` is a colimit diagram.

The source does not say how the product is a cone. The reading is fixed by its proof and by the use
in 1.2.4.13. The cone point is the vertex `(∞, 1)`, where `∞` is the cone point of the right cone of
`K`. The base `Rest K` is the part of the product without this vertex. It is the union of
`(right cone of K) × {0}` and `K × Δ[1]`. The first clause says that there is exactly one
isomorphism from the right cone of `Rest K` to the product which is the inclusion on `Rest K` and
sends the cone point to `(∞, 1)`. So `α` is a colimit diagram when its value at `(∞, 1)` is the
colimit of its restriction to `Rest K`. If `K` is empty, then `α` is an edge and the condition says
that it is an equivalence. If `K` is a point, then `α` is a square and the condition says that it is
a pushout square.

The cofiber of `α` is taken in the quasicategory of functors from the right cone of `K` to `C`. A
cofiber sequence `S` there with top edge `α` exists, and the equivalence holds for each choice of
it. The diagram `cofib α` is the vertex 11 of `S`. The predicate `Stable` lists the three conditions
of 1.1.1.9. -/
@[expose] public def HASpec.colimitTransformationCofiber : Prop :=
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
  let Cone (K : SSet.{u}) : SSet.{u} := simplicialJoin K Δ[0]
  -- the vertex `(∞, 1)` of the product, and the product without this vertex
  let vertex (K : SSet.{u}) : (Δ[0] : SSet.{u}) ⟶ Cone K ⊗ Δ[1] :=
    simplicialJoinInr K Δ[0] ≫ SSet.ι₁
  let Rest (K : SSet.{u}) : (Cone K ⊗ (Δ[1] : SSet.{u})).Subcomplex :=
    HigherToposTheory.fullSubcategory (Cone K ⊗ Δ[1]) fun x ↦
      SSet.HomotopyCategory.objEquiv x ≠ SSet.yonedaEquiv (vertex K)
  let IsRightCone (K : SSet.{u}) (e : Cone (Rest K : SSet.{u}) ≅ Cone K ⊗ Δ[1]) : Prop :=
    simplicialJoinInl _ _ ≫ e.hom = (Rest K).ι ∧ simplicialJoinInr _ _ ≫ e.hom = vertex K
  let cofib {C D : SSet.{u}} (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom D).obj C) : D ⟶ C :=
    (SSet.functionSpaceVertexEquiv D C).symm (S.app (op ⦋0⦌) (squareShapeVertex 1 1))
  ∀ K : SSet.{u}, (∃! e, IsRightCone K e) ∧
    ∀ (C : SSet.{u}) [C.Quasicategory], Stable C → (∀ p : K ⟶ C, ∃ c, IsInfinityColimit p c) →
      ∀ α : Cone K ⊗ Δ[1] ⟶ C,
        (∃ S, CofiberSequence S ∧ squareTopEdge S = curry α) ∧
        ∀ e S, IsRightCone K e → CofiberSequence S → squareTopEdge S = curry α →
          (IsColimitDiagram (e.hom ≫ α) ↔ IsColimitDiagram (cofib S))
