module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Sorting tuples and spaces of monotone tuples

Sorting an `n`-tuple in a linear order with the order topology is continuous. The reason is that
the `k`-th entry of the sorted tuple, counting from 0, is smaller than `a` exactly if more than
`k` entries of the tuple are smaller than `a`.

As an application, let `S` be a set of at most `n` points of a real interval `[a, b]`. The
monotone `n`-tuples in `[a, b]` whose set of entries contains `S` form a contractible space. If `S`
has `c` elements, then such a tuple is obtained in exactly one way from a monotone `(n - c)`-tuple
in `[a, b]` by adding the elements of `S` and sorting. This gives a homeomorphism from the space
of monotone `(n - c)`-tuples, which is convex and compact.
-/

public section

namespace HigherAlgebra.Topology

section Sorting

variable {α : Type*} [LinearOrder α] {n : ℕ}

private theorem card_filter_comp_sort (f : Fin n → α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i ↦ p ((f ∘ Tuple.sort f) i)).card =
      (Finset.univ.filter fun i ↦ p (f i)).card :=
  Finset.card_equiv (Tuple.sort f) (by simp)

/-- Sorting a tuple in a linear order with the order topology is continuous. -/
theorem continuous_comp_sort [TopologicalSpace α] [OrderTopology α] :
    Continuous fun f : Fin n → α ↦ f ∘ Tuple.sort f := by
  refine continuous_pi fun k ↦ OrderTopology.continuous_iff.2 fun a ↦ ⟨?_, ?_⟩ <;>
    refine isOpen_iff_mem_nhds.2 fun f hf ↦ ?_
  · have h : ∀ᶠ g in nhds f, ∀ i, a < f i → a < g i := Filter.eventually_all.2 fun i ↦
      Filter.eventually_imp_distrib_left.2 fun hi ↦
        (continuous_apply i).continuousAt.eventually (lt_mem_nhds hi)
    filter_upwards [h] with g hg
    have key (f : Fin n → α) := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := a)
      (Tuple.monotone_sort f)
    simp only [card_filter_comp_sort _ (· ≤ a)] at key
    refine lt_of_not_ge fun hk ↦ not_le_of_gt (Set.mem_preimage.1 hf)
      ((key f).1 (((key g).2 hk).trans_le (Finset.card_le_card ?_)))
    exact Finset.monotone_filter_right _ fun i _ hi ↦ not_lt.1 fun h' ↦ not_lt.2 hi (hg i h')
  · have h : ∀ᶠ g in nhds f, ∀ i, f i < a → g i < a := Filter.eventually_all.2 fun i ↦
      Filter.eventually_imp_distrib_left.2 fun hi ↦
        (continuous_apply i).continuousAt.eventually (gt_mem_nhds hi)
    filter_upwards [h] with g hg
    have key (f : Fin n → α) := Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := k) (a := a)
      (Tuple.monotone_sort f)
    simp only [card_filter_comp_sort _ (· < a)] at key
    exact (key g).1 (((key f).2 hf).trans_le
      (Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi ↦ hg i hi)))

private theorem eq_of_perm_ofFn {f g : Fin n → α} (hf : Monotone f) (hg : Monotone g)
    (h : (List.ofFn f).Perm (List.ofFn g)) : f = g :=
  List.ofFn_injective (h.eq_of_pairwise' hf.sortedLE_ofFn.pairwise hg.sortedLE_ofFn.pairwise)

end Sorting

variable {a b : ℝ}

/-- The monotone tuples in `[a, b]`. -/
private def monotoneTuples (a b : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  {z | Monotone z ∧ ∀ i, z i ∈ Set.Icc a b}

private theorem convex_monotoneTuples (k : ℕ) : Convex ℝ (monotoneTuples a b k) := by
  intro x hx y hy r s hr hs hrs
  refine ⟨fun i j h ↦ ?_, fun i ↦ (convex_Icc a b) (hx.2 i) (hy.2 i) hr hs hrs⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 h) hr) (mul_le_mul_of_nonneg_left (hy.1 h) hs)

private theorem isCompact_monotoneTuples (k : ℕ) : IsCompact (monotoneTuples a b k) := by
  have h : monotoneTuples a b k = {z | Monotone z} ∩ Set.pi Set.univ fun _ ↦ Set.Icc a b := by
    ext z
    exact and_congr_right fun _ ↦ by simp only [Set.mem_pi, Set.mem_univ, true_imp_iff]
  rw [h]
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left ?_
  simp only [Monotone, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply i) (continuous_apply j)

/-- Let `a ≤ b` be real numbers and let `S` be a set of at most `n` points of the interval
`[a, b]`. The monotone `n`-tuples in `[a, b]` whose set of entries contains `S` form a contractible
space. -/
theorem contractibleSpace_monotone_tuples (hab : a ≤ b) {n : ℕ} {S : Set ℝ}
    (hS : S ⊆ Set.Icc a b) (hn : S.encard ≤ n) :
    ContractibleSpace
      {y : Fin n → ℝ | Monotone y ∧ (∀ i, y i ∈ Set.Icc a b) ∧ S ⊆ Set.range y} := by
  have hfin : S.Finite := Set.finite_of_encard_le_coe hn
  lift S to Finset ℝ using hfin
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  let s : Fin S.card → ℝ := S.orderEmbOfFin rfl
  have hs : Set.range s = S := Finset.range_orderEmbOfFin S rfl
  -- add the elements of `S` to a tuple and sort the result
  let w (z : Fin k → ℝ) : Fin (S.card + k) → ℝ := Fin.append s z
  let v (z : Fin k → ℝ) : Fin (S.card + k) → ℝ := w z ∘ Tuple.sort (w z)
  have hv (z : Fin k → ℝ) : (List.ofFn (v z)).Perm (List.ofFn s ++ List.ofFn z) := by
    rw [← List.ofFn_fin_append]
    exact (Tuple.sort (w z)).ofFn_comp_perm (w z)
  have hv' (z : Fin k → ℝ) (x : ℝ) : x ∈ Set.range (v z) ↔ x ∈ S ∨ x ∈ Set.range z := by
    rw [← Finset.mem_coe, ← hs]
    simpa only [List.mem_append, List.mem_ofFn'] using (hv z).mem_iff (a := x)
  have hw : Continuous w := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa [w] using continuous_const
    · simpa [w] using continuous_apply j
  let Y := {y : Fin (S.card + k) → ℝ | Monotone y ∧ (∀ i, y i ∈ Set.Icc a b) ∧
    (S : Set ℝ) ⊆ Set.range y}
  let f (z : monotoneTuples a b k) : Y := ⟨v z, Tuple.monotone_sort _, fun i ↦ by
    rcases (hv' z _).1 ⟨i, rfl⟩ with h | ⟨j, hj⟩
    exacts [hS h, hj ▸ z.2.2 j], fun x hx ↦ (hv' z x).2 (Or.inl hx)⟩
  have hfv (z) : (f z).1 = v z := rfl
  have hf : Continuous f :=
    (continuous_comp_sort.comp (hw.comp continuous_subtype_val)).subtype_mk _
  have hinj : Function.Injective f := fun z z' h ↦ by
    have h' : v z = v z' := congrArg Subtype.val h
    refine Subtype.ext (eq_of_perm_ofFn z.2.1 z'.2.1 ((List.perm_append_left_iff _).1
      ((hv z).symm.trans ?_)))
    rw [h']
    exact hv z'
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy, hy₁, hy₂⟩
    have hsub : (List.ofFn s).Subperm (List.ofFn y) :=
      List.subperm_of_subset (List.nodup_ofFn.2 (S.orderEmbOfFin rfl).injective) fun x hx ↦
        (List.mem_ofFn' _ _).2 (hy₂ (hs ▸ (List.mem_ofFn' _ _).1 hx))
    obtain ⟨l, hl, hl'⟩ := hsub
    obtain ⟨R, hR⟩ := hl'.exists_perm_append
    have hk : R.length = k := by simpa [hl.length_eq] using hR.length_eq.symm
    obtain ⟨z, hz', hz⟩ : ∃ z : Fin k → ℝ, Monotone z ∧ (List.ofFn z).Perm R := by
      subst hk
      exact ⟨_, Tuple.monotone_sort R.get,
        by simpa using (Tuple.sort R.get).ofFn_comp_perm R.get⟩
    have h : v z = y := eq_of_perm_ofFn (Tuple.monotone_sort _) hy
      ((hv z).trans ((hz.append_left _).trans ((hl.symm.append_right _).trans hR.symm)))
    refine ⟨⟨z, hz', fun i ↦ ?_⟩, Subtype.ext ((hfv _).trans h)⟩
    obtain ⟨j, hj⟩ : z i ∈ Set.range y := h ▸ (hv' z _).2 (Or.inr ⟨i, rfl⟩)
    exact hj ▸ hy₁ j
  have : CompactSpace (monotoneTuples a b k) :=
    isCompact_iff_compactSpace.1 (isCompact_monotoneTuples k)
  have : ContractibleSpace (monotoneTuples a b k) := (convex_monotoneTuples k).contractibleSpace
    ⟨fun _ ↦ a, monotone_const, fun _ ↦ Set.left_mem_Icc.2 hab⟩
  exact (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf).symm.contractibleSpace

end HigherAlgebra.Topology
