module

public import HigherAlgebra.Order.LinearOrderSum
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Blocks of consecutive vertices of a simplex

Let `p i` be natural numbers with sum `m`, for `i` in a finite linearly ordered type `J`. They cut
the vertices of the simplex `⦋m⦌` into blocks. The block of `i` starts at the vertex
`∑ k with k < i, p k` and has `p i + 1` vertices. The last vertex of a block is the first vertex of
the next one. The map `blockInclusion p hp i : ⦋p i⦌ ⟶ ⦋m⦌` is the inclusion of the block of `i`.
For two numbers these are the front face and the back face. The map is the map
`SimplexCategory.subinterval` of Mathlib for the start of the block, see
`blockInclusion_eq_subinterval`.

If the numbers are grouped by an order-preserving map, then the inclusion of a block factors through
the block of its group.
-/

public section

open CategoryTheory HigherAlgebra.LinearOrderSum
open scoped Simplicial

universe w w'

namespace HigherAlgebra.SimplexCategory

/-- Two maps between simplices are equal if they have the same values as natural numbers. -/
theorem hom_ext_val {a b : ℕ} {φ ψ : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ j : Fin (a + 1), (φ.toOrderHom j : ℕ) = ψ.toOrderHom j) : φ = ψ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext (h j)))

/-- The values of the face `δ c` as natural numbers. -/
theorem δ_val {a : ℕ} (c : Fin (a + 2)) (j : Fin (a + 1)) :
    ((SimplexCategory.δ c).toOrderHom j : ℕ) = if (j : ℕ) < c then (j : ℕ) else j + 1 := by
  change ((c.succAbove j : Fin (a + 2)) : ℕ) = _
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-- The values of the degeneracy `σ c` as natural numbers. -/
theorem σ_val {a : ℕ} (c : Fin (a + 1)) (j : Fin (a + 2)) :
    ((SimplexCategory.σ c).toOrderHom j : ℕ) = if (j : ℕ) ≤ c then (j : ℕ) else j - 1 := by
  change ((c.predAbove j : Fin (a + 1)) : ℕ) = _
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> first | omega | simp

variable {J : Type w} [Fintype J] [LinearOrder J]

/-- The inclusion of the block of `i`. It sends the vertex `l` to `∑ k with k < i, p k + l`. -/
@[expose] def blockInclusion (p : J → ℕ) {m : ℕ} (hp : ∑ i, p i = m) (i : J) : ⦋p i⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom
    { toFun := fun l => ⟨∑ k with k < i, p k + l, by
        have := sum_lt_add_le_sum p i
        omega⟩
      monotone' := fun _ _ h => Fin.mk_le_mk.2 (Nat.add_le_add_left h _) }

/-- The values of the inclusion of a block. -/
theorem blockInclusion_val (p : J → ℕ) {m : ℕ} (hp : ∑ i, p i = m) (i : J) (l : Fin (p i + 1)) :
    ((blockInclusion p hp i).toOrderHom l : ℕ) = ∑ k with k < i, p k + l :=
  rfl

/-- The inclusion of a block is the inclusion of the subinterval that starts at the first vertex of
the block. -/
theorem blockInclusion_eq_subinterval (p : J → ℕ) {m : ℕ} (hp : ∑ i, p i = m) (i : J) :
    blockInclusion p hp i = SimplexCategory.subinterval (∑ k with k < i, p k) (p i)
      ((sum_lt_add_le_sum p i).trans_eq hp) :=
  hom_ext_val fun _ => Nat.add_comm _ _

variable {I : Type w'} [Fintype I] [LinearOrder I] (α : J →o I)

/-- If the numbers are grouped by an order-preserving map, then the inclusion of a block is the
inclusion of the block in its group, followed by the inclusion of the block of the group. -/
theorem blockInclusion_comp_blockInclusion (p : J → ℕ) {m : ℕ} (hp : ∑ j, p j = m) (i : I)
    (j : {j // α j = i}) :
    blockInclusion (fun j : {j // α j = i} => p j) rfl j ≫
        blockInclusion (fun i => ∑ j : {j // α j = i}, p j)
          ((Fintype.sum_fiberwise α p).trans hp) i =
      blockInclusion p hp j.1 := by
  refine hom_ext_val fun l => ?_
  rw [blockInclusion_val, ← sum_lt_fiber_add α p i j, add_assoc]
  rfl

end HigherAlgebra.SimplexCategory
