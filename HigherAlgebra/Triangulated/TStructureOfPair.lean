module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# t-structures from one pair of classes

Mathlib indexes the two halves of a t-structure by all integers. Here a t-structure is built from
only two classes `P` and `Q` of objects, which become `le 0` and `ge 0`. Conversely, a t-structure
is determined by `le 0` and `ge 0`, and already by one of them, since `ge 1` consists of the
objects that receive no nonzero map from `le 0`, and `le (-1)` of the objects that have no nonzero
map to `ge 0`. The classes at the other indices are the shifts of those at zero.

The indexing is cohomological, as in Mathlib.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

universe v u

namespace HigherAlgebra.Triangulated

/-- The essential image of a class of objects under a shift is the inverse image under the
opposite shift. -/
theorem map_shiftFunctor_eq_shift {D : Type u} [Category.{v} D] [HasShift D ℤ]
    (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] (n m : ℤ) (h : n + m = 0) :
    P.map (shiftFunctor D n) = P.shift m := by
  obtain rfl : m = -n := by lia
  ext X
  constructor
  · rintro ⟨Y, hY, ⟨e⟩⟩
    exact P.prop_of_iso ((shiftEquiv D n).unitIso.app Y ≪≫ (shiftFunctor D (-n)).mapIso e) hY
  · intro h
    exact ⟨_, h, ⟨(shiftEquiv D n).counitIso.app X⟩⟩

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The class `le m` consists of the shifts by `-m` of the objects of `le 0`. -/
theorem map_shiftFunctor_le_zero (t : TStructure D) (n m : ℤ) (h : n + m = 0) :
    (t.le 0).map (shiftFunctor D n) = t.le m := by
  rw [map_shiftFunctor_eq_shift _ n m h, t.shift_le m 0 m (by lia)]

/-- The class `ge m` consists of the shifts by `-m` of the objects of `ge 0`. -/
theorem map_shiftFunctor_ge_zero (t : TStructure D) (n m : ℤ) (h : n + m = 0) :
    (t.ge 0).map (shiftFunctor D n) = t.ge m := by
  rw [map_shiftFunctor_eq_shift _ n m h, t.shift_ge m 0 m (by lia)]

/-- An object belongs to `ge b` exactly when it receives no nonzero map from `le (b - 1)`. -/
theorem ge_iff_forall_eq_zero (t : TStructure D) (a b : ℤ) (h : a + 1 = b) (X : D) :
    t.ge b X ↔ ∀ Y : D, t.le a Y → ∀ f : Y ⟶ X, f = 0 := by
  rw [t.ge_iff_isGE, t.isGE_iff_orthogonal a b h]
  exact ⟨fun H Y hY f => H Y f ⟨hY⟩, fun H Y f hY => H Y hY.le f⟩

/-- An object belongs to `le a` exactly when it has no nonzero map to `ge (a + 1)`. -/
theorem le_iff_forall_eq_zero (t : TStructure D) (a b : ℤ) (h : a + 1 = b) (X : D) :
    t.le a X ↔ ∀ Y : D, t.ge b Y → ∀ f : X ⟶ Y, f = 0 := by
  rw [t.le_iff_isLE, t.isLE_iff_orthogonal a b h]
  exact ⟨fun H Y hY f => H Y f ⟨hY⟩, fun H Y f hY => H Y hY.ge f⟩

/-- A t-structure is determined by its two classes at zero. -/
theorem tStructure_ext {t t' : TStructure D} (h : t.le 0 = t'.le 0) (h' : t.ge 0 = t'.ge 0) :
    t = t' := by
  have a : t.le = t'.le := by
    funext n
    rw [← t.shift_le n 0 n (by lia), ← t'.shift_le n 0 n (by lia), h]
  have b : t.ge = t'.ge := by
    funext n
    rw [← t.shift_ge n 0 n (by lia), ← t'.shift_ge n 0 n (by lia), h']
  cases t; cases t'; cases a; cases b; rfl

/-- A t-structure is determined by its class `le 0`. -/
theorem tStructure_eq_of_le_zero {t t' : TStructure D} (h : t.le 0 = t'.le 0) : t = t' := by
  refine tStructure_ext h ?_
  have : t.ge 1 = t'.ge 1 := by
    ext X
    rw [ge_iff_forall_eq_zero t 0 1 rfl, ge_iff_forall_eq_zero t' 0 1 rfl, h]
  rw [← t.shift_ge (-1) 1 0 rfl, ← t'.shift_ge (-1) 1 0 rfl, this]

/-- A t-structure is determined by its class `ge 0`. -/
theorem tStructure_eq_of_ge_zero {t t' : TStructure D} (h : t.ge 0 = t'.ge 0) : t = t' := by
  refine tStructure_ext ?_ h
  have : t.le (-1) = t'.le (-1) := by
    ext X
    rw [le_iff_forall_eq_zero t (-1) 0 rfl, le_iff_forall_eq_zero t' (-1) 0 rfl, h]
  rw [← t.shift_le 1 (-1) 0 rfl, ← t'.shift_le 1 (-1) 0 rfl, this]

/-- The t-structure with `le 0 = P` and `ge 0 = Q`. The assumptions are that there are no nonzero
maps from `P` to `Q⟦-1⟧`, that `P` is stable under the shift by one and `Q` under the shift by
minus one, and that every object is an extension of an object of `Q⟦-1⟧` by an object of `P`. -/
def tStructureOfPair (P Q : ObjectProperty D) [P.IsClosedUnderIsomorphisms]
    [Q.IsClosedUnderIsomorphisms]
    (zero : ∀ X Y : D, P X → Q Y → ∀ f : X ⟶ Y⟦(-1 : ℤ)⟧, f = 0)
    (map_le : P.map (shiftFunctor D (1 : ℤ)) ≤ P)
    (map_le' : Q.map (shiftFunctor D (-1 : ℤ)) ≤ Q)
    (exists_triangle : ∀ X : D, ∃ (X' X'' : D) (f : X' ⟶ X) (g : X ⟶ X'')
      (h : X'' ⟶ X'⟦(1 : ℤ)⟧), P X' ∧ Q.map (shiftFunctor D (-1 : ℤ)) X'' ∧
        Triangle.mk f g h ∈ distTriang D) :
    TStructure D where
  le n := P.shift n
  ge n := Q.shift n
  le_shift n a n' h X hX := by
    rw [← P.shift_shift a n' n h] at hX
    exact hX
  ge_shift n a n' h X hX := by
    rw [← Q.shift_shift a n' n h] at hX
    exact hX
  zero' X Y f hX hY := by
    rw [P.shift_zero] at hX
    let e := (shiftEquiv D (1 : ℤ)).unitIso.app Y
    exact (cancel_mono e.hom).1 ((zero X _ hX hY (f ≫ e.hom)).trans zero_comp.symm)
  le_zero_le := by
    rw [P.shift_zero]
    exact fun X hX => map_le _ (P.prop_map_obj _ hX)
  ge_one_le := by
    rw [Q.shift_zero, ← map_shiftFunctor_eq_shift Q (-1) 1 (by lia)]
    exact map_le'
  exists_triangle_zero_one X := by
    obtain ⟨A, B, f, g, h, hA, hB, mem⟩ := exists_triangle X
    rw [map_shiftFunctor_eq_shift Q (-1) 1 (by lia)] at hB
    exact ⟨A, B, by rwa [P.shift_zero], hB, f, g, h, mem⟩

/-- Two classes of objects are `le 0` and `ge 0` of a t-structure exactly when they are closed
under isomorphism and satisfy the three conditions of `tStructureOfPair`. -/
theorem exists_tStructure_iff (P Q : ObjectProperty D) :
    (∃ t : TStructure D, t.le 0 = P ∧ t.ge 0 = Q) ↔
      P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
        (∀ X Y : D, P X → Q Y → ∀ f : X ⟶ Y⟦(-1 : ℤ)⟧, f = 0) ∧
        (P.map (shiftFunctor D (1 : ℤ)) ≤ P ∧ Q.map (shiftFunctor D (-1 : ℤ)) ≤ Q) ∧
        ∀ X : D, ∃ (X' X'' : D) (f : X' ⟶ X) (g : X ⟶ X'') (h : X'' ⟶ X'⟦(1 : ℤ)⟧),
          P X' ∧ Q.map (shiftFunctor D (-1 : ℤ)) X'' ∧ Triangle.mk f g h ∈ distTriang D := by
  constructor
  · rintro ⟨t, rfl, rfl⟩
    refine ⟨inferInstance, inferInstance, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro X Y hX hY f
      exact t.zero' f hX (t.ge_shift 0 (-1) 1 (by lia) Y hY)
    · rw [map_shiftFunctor_le_zero t 1 (-1) rfl]
      exact t.le_monotone (by lia)
    · rw [map_shiftFunctor_ge_zero t (-1) 1 rfl]
      exact t.ge_one_le
    · intro X
      obtain ⟨A, B, hA, hB, f, g, h, mem⟩ := t.exists_triangle_zero_one X
      exact ⟨A, B, f, g, h, hA, by rwa [map_shiftFunctor_ge_zero t (-1) 1 rfl], mem⟩
  · rintro ⟨_, _, zero, ⟨map_le, map_le'⟩, exists_triangle⟩
    exact ⟨tStructureOfPair P Q zero map_le map_le' exists_triangle, P.shift_zero ℤ,
      Q.shift_zero ℤ⟩

end HigherAlgebra.Triangulated
