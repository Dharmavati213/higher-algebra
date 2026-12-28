module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.2.4.19 (p. 76). Let `C` be a stable quasicategory, let `n` be a natural
number, and let `F` be a functor to `C` from the opposite of the category of the finite ordinals
`[k]` with `-1 ≤ k ≤ n`. The following conditions are equivalent.
1. `F` is a left Kan extension of its restriction to the objects `[k]` with `0 ≤ k`.
2. `F` is a right Kan extension of its restriction to the objects `[k]` with `k ≤ n - 1`.

The object `[-1]` is the empty ordinal, which `AugmentedSimplexCategory` adds as a new initial
object. The index is the full subcategory `Truncated` of this category, and `degree` is the number
`k`. For `n = 0` the index is the opposite of `[-1] → [0]`. The first restriction is then the value
at `[0]` and the second is the value at `[-1]`.

Kan extension means Kan extension along a full subcategory, as in Higher Topos Theory, Definition
4.3.2.2, and its dual. The predicates `IsPointwiseLeftKan` and `IsPointwiseRightKan` ask that at
every object the cone given by `F` is a colimit diagram, or a limit diagram. The full subcategory
is given by a property of the objects. `AsSmall` moves a category to the universe `u` and does not
change its objects and maps. The predicate `Stable` lists the three conditions of 1.1.1.9. -/
@[expose] public def HASpec.truncatedKanExtension : Prop :=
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
  ∀ (C : SSet.{u}) [C.Quasicategory], Stable C → ∀ n : ℕ,
    let Truncated : ObjectProperty AugmentedSimplexCategory := fun a ↦ augmentedSimplexDegree a ≤ n
    let Index : SSet.{u} := nerve (AsSmall.{u} Truncated.FullSubcategory)ᵒᵖ
    let degree (x : Index.HomotopyCategory) : ℤ :=
      augmentedSimplexDegree
        (AsSmall.down.obj ((SSet.HomotopyCategory.objEquiv x).obj 0).unop).obj
    ∀ F : Index ⟶ C,
      IsPointwiseLeftKan (fun x ↦ 0 ≤ degree x) F ↔ IsPointwiseRightKan (fun x ↦ degree x ≤ n - 1) F
