module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicTopology.MooreComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

@[expose] public section

open CategoryTheory Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.2.11. Let `f : A ⟶ B` be a map of simplicial abelian groups.

First claim. The map of underlying simplicial sets is a Kan fibration if and only if the map
`N_n(A) → N_n(B)` of normalized chain complexes is surjective for every `n > 0`. Nothing is asked
in degree `0`.

Second claim (added here, not stated in the source). This spells out the surjectivity in degree
`n + 1` in terms of simplices. Every `b` in `B_{n + 1}` whose faces
`d_1, …, d_{n + 1}` vanish is the image of some `a` in `A_{n + 1}` whose faces
`d_1, …, d_{n + 1}` vanish. The face `d_0` is not restricted.

The normalized chain complex is Mathlib's `normalizedMooreComplex`. Its term in degree `n` is the
common kernel of the faces of positive index, and its differential is `d_0`, as in
Definition 1.2.3.9. Complexes that vanish in negative degrees are replaced by `ChainComplex _ ℕ`.
The face `d_i` is `X.δ i`, and `i.succ` runs over `1, …, n + 1` as `i` runs over `Fin (n + 1)`.
Mathlib's `Fibration` for simplicial sets is the right lifting property for the horn inclusions
`Λ[m + 1, i] ⟶ Δ[m + 1]` with `0 ≤ i ≤ m + 1`. -/
def kanFibrationNormalized : Prop :=
  ∀ {A B : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ B),
    let U : SimplicialObject AddCommGrpCat.{u} ⥤ SSet.{u} :=
      (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{u})
    let N := AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}
    (Fibration (U.map f) ↔ ∀ n : ℕ, 0 < n → Function.Surjective ((N.map f).f n)) ∧
    ∀ n : ℕ, Function.Surjective ((N.map f).f (n + 1)) ↔
      ∀ b : B _⦋n + 1⦌, (∀ i : Fin (n + 1), B.δ i.succ b = 0) →
        ∃ a : A _⦋n + 1⦌, (∀ i : Fin (n + 1), A.δ i.succ a = 0) ∧ f.app (op ⦋n + 1⦌) a = b

end HASpec
