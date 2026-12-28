module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import Mathlib.CategoryTheory.Triangulated.Triangulated

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe v u

namespace HASpec

/-- Higher Algebra, Definition 1.2.1.1. Let `P` and `Q` be classes of objects of a triangulated
category `D`, read as the printed `D≥0` and `D≤0`. They are closed under isomorphism and satisfy
the printed conditions (1)–(3) exactly when they are the classes `le 0` and `ge 0` of a Mathlib
t-structure. That t-structure is unique.

Mathlib uses cohomological indexing, so its `le 0` is the printed `D≥0` and its `ge 0` is the
printed `D≤0`. The class `P.map (shiftFunctor D n)` consists of the objects isomorphic to some
`X⟦n⟧` with `X` in `P`. It is the printed `P[n]`. A fiber sequence `X' ⟶ X ⟶ X''` is a pair of
maps that extends to a distinguished triangle. -/
def tStructure : Prop :=
  ∀ (D : Type u) [Category.{v} D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D],
    (∀ P Q : ObjectProperty D,
      (P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
        (∀ X Y : D, P X → Q Y → ∀ f : X ⟶ Y⟦(-1 : ℤ)⟧, f = 0) ∧
        (P.map (shiftFunctor D (1 : ℤ)) ≤ P ∧ Q.map (shiftFunctor D (-1 : ℤ)) ≤ Q) ∧
        ∀ X : D, ∃ (X' X'' : D) (f : X' ⟶ X) (g : X ⟶ X'') (h : X'' ⟶ X'⟦(1 : ℤ)⟧),
          P X' ∧ Q.map (shiftFunctor D (-1 : ℤ)) X'' ∧ Triangle.mk f g h ∈ distTriang D) ↔
        ∃ t : TStructure D, t.le 0 = P ∧ t.ge 0 = Q) ∧
    ∀ t t' : TStructure D, t.le 0 = t'.le 0 → t.ge 0 = t'.ge 0 → t = t'

end HASpec
