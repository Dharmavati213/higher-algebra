module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Preadditive.Biproducts

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.1.2.9 (pp. 24–25). Let `C` be a pointed quasicategory in which every
arrow is the top edge of a pushout square with a zero object at the vertex 01. This is the
condition that `C` admits cofibers. If the suspension functor is an equivalence, then the homotopy
category of `C` is additive.

The suspension functor is the one constructed before Remark 1.1.2.6. The local predicate
`SuspensionSection` describes a map `s` from `C` to squares in `C`. It asks that every `s x` is a
pushout square with zero objects at 10 and 01, and that evaluation of `s` at 00 is the identity.
So `s` is a section of the evaluation map on the full subcategory of suspension squares. The
suspension functor of `s` is the evaluation of `s` at 11. The first clause says that a section
exists. The second clause holds for every section. Being an equivalence means being a categorical
equivalence of simplicial sets.

As in 1.1.2.1, additive means that there are finite products and a `Preadditive` structure. By
1.1.2.1 the addition of such a structure is unique, so no choice is hidden. -/
@[expose] public def HASpec.homotopyCategoryAdditive : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    (∀ f : Δ[1] ⟶ C, ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsZero C (ρ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare ρ ∧
        squareTopEdge ρ = f) →
    let SuspensionSection (s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) : Prop :=
      s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
        ∀ x : C _⦋0⦌,
          let σ := (SSet.functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C).symm
            (s.app (op ⦋0⦌) x)
          IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
            IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ
    (∃ s, SuspensionSection s) ∧
      ∀ s, SuspensionSection s →
        SSet.categoricalEquivalences (s ≫ evalAtVertex (squareShapeVertex 1 1) C) →
          HasFiniteProducts C.HomotopyCategory ∧ Nonempty (Preadditive C.HomotopyCategory)
