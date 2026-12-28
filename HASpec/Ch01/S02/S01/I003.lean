module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import Mathlib.CategoryTheory.Triangulated.Triangulated

@[expose] public section

open CategoryTheory CategoryTheory.Triangulated

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.2.1.3. Each half of a t-structure on a triangulated category
determines the other. The first clause is the printed example. An object `X` lies in `D≤-1`
exactly when every map to `X` from an object of `D≥0` is zero. The second clause is its dual,
which describes `D≥1` by maps to objects of `D≤0`. The next two clauses are the same descriptions
at every index `n`. The last two say that t-structures with the same `D≥0`, or with the same
`D≤0`, are equal.

Mathlib uses cohomological indexing, so `D≥0` is `t.le 0` and `D≤0` is `t.ge 0`. The classes
`above n` and `below n` are the printed `D≥n = D≥0[n]` and `D≤n = D≤0[n]`, closed under
isomorphism. -/
def tStructureHalves : Prop :=
  ∀ (D : Type u) [Category.{v} D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    (t : TStructure D),
    let above (n : ℤ) : ObjectProperty D := (t.le 0).map (shiftFunctor D n)
    let below (n : ℤ) : ObjectProperty D := (t.ge 0).map (shiftFunctor D n)
    (∀ X : D, below (-1) X ↔ ∀ Y : D, t.le 0 Y → ∀ f : Y ⟶ X, f = 0) ∧
      (∀ X : D, above 1 X ↔ ∀ Y : D, t.ge 0 Y → ∀ f : X ⟶ Y, f = 0) ∧
      (∀ (n : ℤ) (X : D), below (n - 1) X ↔ ∀ Y : D, above n Y → ∀ f : Y ⟶ X, f = 0) ∧
      (∀ (n : ℤ) (X : D), above (n + 1) X ↔ ∀ Y : D, below n Y → ∀ f : X ⟶ Y, f = 0) ∧
      (∀ t' : TStructure D, t.le 0 = t'.le 0 → t = t') ∧
      ∀ t' : TStructure D, t.ge 0 = t'.ge 0 → t = t'

end HASpec
