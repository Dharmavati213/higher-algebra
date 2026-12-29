module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max

/-!
# Sums over finite linear orders

Let `q i` be natural numbers, for `i` in a finite linear order `J`. They cut the numbers below
`∑ k, q k` into blocks. The block of `i` starts at `∑ k with k < i, q k` and has `q i` elements. We
show that a sum over the numbers below `∑ k, q k` can be taken block by block, that every such
number lies in a block, and that the blocks follow each other in the order of `J`.

There is also a telescoping sum over the initial segments of `J`, and a formula for the sum over the
elements below `j` if `J` is divided into groups by an order-preserving map. The first proofs are by
induction on a finite subset, adding a new largest element in each step.
-/

public section

universe w w'

namespace HigherAlgebra.LinearOrderSum

variable {J : Type w} [Fintype J] [LinearOrder J]

/-- A telescoping sum over a finite linear order. The terms are differences of the values of a
function `t` on the set of elements below `i` and the set of elements up to `i`. -/
theorem sum_initialSegment_sub {M : Type*} [AddCommGroup M] (t : Finset J → M) :
    ∑ i, (t {k | k < i} - t {k | k ≤ i}) = t ∅ - t Finset.univ := by
  suffices h : ∀ s : Finset J, ∑ i ∈ s, (t {k ∈ s | k < i} - t {k ∈ s | k ≤ i}) = t ∅ - t s from
    h Finset.univ
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have h (i) (hi : i ∈ s) : t {k ∈ insert a s | k < i} - t {k ∈ insert a s | k ≤ i} =
        t {k ∈ s | k < i} - t {k ∈ s | k ≤ i} := by
      rw [Finset.filter_insert, Finset.filter_insert, ite_eq_right (ha i hi).not_gt,
        ite_eq_right (ha i hi).not_ge]
    rw [Finset.sum_insert fun h => lt_irrefl a (ha a h), Finset.sum_congr rfl h, ih,
      Finset.filter_insert, Finset.filter_insert, ite_eq_right (lt_irrefl a),
      ite_eq_left (le_refl a), Finset.filter_true_of_mem ha,
      Finset.filter_true_of_mem fun k hk => (ha k hk).le, add_comm, sub_add_sub_cancel]

/-- A sum over the numbers below `∑ k, q k` can be taken block by block. -/
theorem sum_blocks {M : Type*} [AddCommMonoid M] (q : J → ℕ) (f : ℕ → M) :
    ∑ i, ∑ j ∈ Finset.range (q i), f (∑ k with k < i, q k + j) =
      ∑ c ∈ Finset.range (∑ k, q k), f c := by
  suffices h : ∀ s : Finset J, ∑ i ∈ s, ∑ j ∈ Finset.range (q i), f (∑ k ∈ s with k < i, q k + j) =
      ∑ c ∈ Finset.range (∑ k ∈ s, q k), f c from h Finset.univ
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have ha' : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert ha', Finset.sum_insert ha', add_comm (q a), Finset.sum_range_add, ← ih,
      add_comm, Finset.filter_insert, ite_eq_right (lt_irrefl a), Finset.filter_true_of_mem ha]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
    rw [Finset.filter_insert, ite_eq_right (ha i hi).not_gt]

/-- The block of `i` ends before the block of `j` starts, or at the same vertex, if `i < j`. -/
theorem sum_lt_add_le_sum_lt (p : J → ℕ) {i j : J} (h : i < j) :
    ∑ k with k < i, p k + p i ≤ ∑ k with k < j, p k := by
  rw [add_comm, ← Finset.sum_insert (by simp)]
  refine Finset.sum_le_sum_of_subset fun k hk => ?_
  rcases Finset.mem_insert.1 hk with rfl | hk
  · simpa using h
  · simpa using (Finset.mem_filter.1 hk).2.trans h

/-- Every block ends at a vertex of the simplex. -/
theorem sum_lt_add_le_sum (p : J → ℕ) (i : J) : ∑ k with k < i, p k + p i ≤ ∑ k, p k := by
  rw [add_comm, ← Finset.sum_insert (by simp)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Every edge between neighbouring vertices lies in a block. -/
theorem exists_mem_block (p : J → ℕ) {k : ℕ} (hk : k < ∑ i, p i) :
    ∃ i, ∑ l with l < i, p l ≤ k ∧ k < ∑ l with l < i, p l + p i := by
  by_contra! h
  have h1 := sum_blocks p fun c => if c = k then 1 else 0
  replace h1 : _ = 1 := h1.trans ((Finset.sum_ite_eq' _ _ _).trans
    (ite_eq_left (Finset.mem_range.2 hk)))
  refine zero_ne_one (Eq.trans (Eq.symm ?_) h1)
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ite_eq_right fun hj' => ?_
  have := h i (hj' ▸ Nat.le_add_right _ _)
  have := Finset.mem_range.1 hj
  omega

variable {I : Type w'} [Fintype I] [LinearOrder I] (α : J →o I)

/-- The elements below `j` are those in earlier groups and the smaller ones in the group of `j`. -/
theorem sum_lt_fiber_add {M : Type*} [AddCommMonoid M] (p : J → M) (i : I) (j : {j // α j = i}) :
    ∑ i' with i' < i, ∑ j' : {j // α j = i'}, p j' + ∑ j' with j' < j, p j' =
      ∑ j' with j' < j.1, p j' := by
  have h₁ : ∑ i' with i' < i, ∑ j' : {j // α j = i'}, p j' = ∑ j' with α j' < i, p j' := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Fintype.sum_fiberwise α]
    refine Finset.sum_congr rfl fun i' _ => ?_
    split_ifs with h
    · exact Finset.sum_congr rfl fun j' _ => (ite_eq_left (by rw [j'.2]; exact h)).symm
    · exact (Finset.sum_eq_zero fun j' _ => ite_eq_right (by rw [j'.2]; exact h)).symm
  have h₂ : ∑ j' with j' < j, p j' = ∑ j' with α j' = i ∧ j' < j.1, p j' := by
    rw [← Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun j => α j = i) (by simp)
      fun j' => if j' < j.1 then p j' else 0).symm
  rw [h₁, h₂, ← Finset.sum_union]
  · refine Finset.sum_congr (Finset.ext fun j' => ?_) fun _ _ => rfl
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact α.monotone.reflect_lt (by rwa [j.2])
      · exact h.2
    · intro h
      rcases (α.monotone h.le).lt_or_eq with h' | h'
      · exact .inl (by rwa [j.2] at h')
      · exact .inr ⟨h'.trans j.2, h⟩
  · refine Finset.disjoint_filter.2 fun j' _ h h' => ?_
    exact h.ne h'.1

end HigherAlgebra.LinearOrderSum
