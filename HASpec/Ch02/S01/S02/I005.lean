module

public import HigherToposTheory.Chapter5.FactorizationSystems

open CategoryTheory Opposite SSet
open HigherToposTheory (IsFactorizationSystem IsPCocartesianEdge edgeSource)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 2.1.2.5. Let `p : C ⟶ D` be an inner fibration of ∞-categories and
`(SL, SR)` a factorization system on `D`. Suppose that for every vertex `x` of `C`, every edge of
`SL` with source `p x` has a `p`-coCartesian lift with source `x`. Then the `p`-coCartesian edges
over `SL` and all edges over `SR` form a factorization system on `C`.

Collections of morphisms are sets of edges `Δ[1] ⟶ C`. The library structure
`IsFactorizationSystem` states the three conditions of HTT, Definition 5.2.8.8: closure of both
classes under retracts, orthogonality, and factorization of every edge by a 2-simplex. -/
@[expose] public def HASpec.liftedFactorizationSystem : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (SL SR : Set ((Δ[1] : SSet.{u}) ⟶ D)),
    IsFactorizationSystem SL SR →
    (∀ (x : C _⦋0⦌) (a : (Δ[1] : SSet.{u}) ⟶ D), a ∈ SL → edgeSource a = p.app (op ⦋0⦌) x →
      ∃ e : (Δ[1] : SSet.{u}) ⟶ C, edgeSource e = x ∧ e ≫ p = a ∧ IsPCocartesianEdge p e) →
    IsFactorizationSystem {e | IsPCocartesianEdge p e ∧ e ≫ p ∈ SL}
      {e | e ≫ p ∈ SR}
