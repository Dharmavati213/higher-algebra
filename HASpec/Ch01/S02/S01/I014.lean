module

public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.StronglySaturatedClasses

open CategoryTheory MonoidalCategory SSet HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
open scoped Simplicial

universe w u

/-- Higher Algebra, Definition 1.2.1.14. Let `C` be a quasicategory with pushouts. A collection
`S` of edges of `C` is quasisaturated when it contains all equivalences, has the two out of three
property for every 2-simplex, and contains `f'` whenever `f'` is a pushout of some `f` in `S`.
Any intersection of quasisaturated collections is quasisaturated. Every collection of edges lies
in a unique smallest quasisaturated one, the collection that it generates.

A 2-simplex with vertices `X`, `Y`, `Z` has the edges `f` (from 0 to 1), `g` (from 1 to 2) and
`h` (from 0 to 2). In a square, `X`, `X'`, `Y`, `Y'` are the vertices 00, 10, 01, 11. So `f` is
the left edge and `f'` is the right edge. The empty family is allowed, and its intersection
consists of all edges.

The last clause is not printed in this item. It compares the three conditions with the strongly
saturated classes of Higher Topos Theory, Definition 5.5.4.5. If `C` has small colimits, these are
the quasisaturated collections that span a full subcategory of `Fun(Δ¹, C)` stable under small
colimits. -/
@[expose] public def HASpec.quasisaturated : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], AdmitsPushouts C →
    let Quasisaturated (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Prop :=
      (∀ f : (Δ[1] : SSet.{u}) ⟶ C, IsEquivalenceEdge f → f ∈ S) ∧
      (∀ σ : (Δ[2] : SSet.{u}) ⟶ C,
        let f := stdSimplex.δ 2 ≫ σ
        let g := stdSimplex.δ 0 ≫ σ
        let h := stdSimplex.δ 1 ≫ σ
        (f ∈ S → g ∈ S → h ∈ S) ∧ (f ∈ S → h ∈ S → g ∈ S) ∧ (g ∈ S → h ∈ S → f ∈ S)) ∧
      (∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ →
        squareLeftEdge σ ∈ S → squareRightEdge σ ∈ S)
    (∀ F : Set (Set ((Δ[1] : SSet.{u}) ⟶ C)),
      (∀ S ∈ F, Quasisaturated S) → Quasisaturated (⋂₀ F)) ∧
    (∀ S : Set ((Δ[1] : SSet.{u}) ⟶ C), ∃! T, IsLeast {U | Quasisaturated U ∧ S ⊆ U} T) ∧
    (PresheafAmbient.AdmitsSmallColimits.{w, u} C →
      ∀ S : Set ((Δ[1] : SSet.{u}) ⟶ C), IsStronglySaturatedClass.{u, w} S ↔
        Quasisaturated S ∧ IsStableUnderSmallColimits.{w, u} (arrowObjectProperty S))
