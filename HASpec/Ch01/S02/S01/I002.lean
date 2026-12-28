module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import Mathlib.CategoryTheory.Triangulated.Triangulated

@[expose] public section

open CategoryTheory CategoryTheory.Triangulated

universe v u

namespace HASpec

/-- Higher Algebra, Notation 1.2.1.2. For a t-structure on a triangulated category, `D≥n` is the
shift `D≥0[n]` and `D≤n` is the shift `D≤0[n]`. In Mathlib's cohomological indexing these are the
classes `le (-n)` and `ge (-n)`. The last two clauses record the homological convention. The
classes `D≥n` get smaller and the classes `D≤n` get larger as `n` grows.

Here `D≥0` is `t.le 0` and `D≤0` is `t.ge 0`. The class `P.map (shiftFunctor D n)` consists of the
objects isomorphic to some `X⟦n⟧` with `X` in `P`. -/
def tStructureIndexing : Prop :=
  ∀ (D : Type u) [Category.{v} D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    (t : TStructure D),
    let above (n : ℤ) : ObjectProperty D := (t.le 0).map (shiftFunctor D n)
    let below (n : ℤ) : ObjectProperty D := (t.ge 0).map (shiftFunctor D n)
    (∀ n : ℤ, above n = t.le (-n)) ∧ (∀ n : ℤ, below n = t.ge (-n)) ∧
      (∀ m n : ℤ, m ≤ n → above n ≤ above m) ∧ ∀ m n : ℤ, m ≤ n → below m ≤ below n

end HASpec
