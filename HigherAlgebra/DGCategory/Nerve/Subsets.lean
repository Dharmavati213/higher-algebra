module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Basic

/-!
# Subsets of a finite ordinal with given ends

A simplex of dimension `n` of the differential graded nerve has one component for every subset `I`
of `Fin (n + 1)` with at least two elements. The degree of the component is the number of elements
strictly between the least element `a` and the greatest element `b` of `I`. The predicate
`HasEnds I a b m` says that `a < b` are the ends of `I` and that `m` elements lie between them.

An element `i` between the ends cuts `I` into the two parts `above I i` and `below I i`, which both
contain `i`. It can also be removed from `I`. This file has the elementary facts on the ends, the
degrees and the signs of these three subsets.
-/

@[expose] public section

open Finset

namespace HigherAlgebra.DGNerve

variable {n : ℕ}

/-- The subset `I` has least element `a`, greatest element `b` and `m` elements between them, with
`a < b`. -/
abbrev HasEnds (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : Prop :=
  a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) ∧ #I = m + 2

/-- The elements of `I` that are at least `i`. -/
abbrev above (I : Finset (Fin (n + 1))) (i : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  {j ∈ I | i ≤ j}

/-- The elements of `I` that are at most `i`. -/
abbrev below (I : Finset (Fin (n + 1))) (i : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  {j ∈ I | j ≤ i}

/-- The elements of `I` strictly between `a` and `b`. -/
abbrev between (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  {j ∈ I | a < j ∧ j < b}

/-- The sign `(-1) ^ r`, where `r` is the number of elements of `I` greater than `i`. -/
abbrev signAt (I : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  (-1 : ℤ) ^ #{j ∈ I | i < j}

variable {I : Finset (Fin (n + 1))} {a b i : Fin (n + 1)} {m : ℤ}

/-- The two parts of `I` cut at `i` have only `i` in common. -/
theorem card_above_add_card_below (hi : i ∈ I) : #(above I i) + #(below I i) = #I + 1 := by
  grind [card_union_add_card_inter,
    show {j ∈ I | i ≤ j} ∪ {j ∈ I | j ≤ i} = I by grind,
    show {j ∈ I | i ≤ j} ∩ {j ∈ I | j ≤ i} = {i} by grind]

/-- The sign in terms of the part above `i`. -/
theorem signAt_eq_neg_pow (hi : i ∈ I) : signAt I i = -(-1) ^ #(above I i) := by
  have : above I i = insert i {j ∈ I | i < j} := by grind
  rw [this, card_insert_of_notMem (by grind), pow_succ]
  simp [signAt]

namespace HasEnds

/-- Removing an element between the ends keeps the ends and lowers the degree by one. -/
theorem erase (h : HasEnds I a b m) (hi : i ∈ between I a b) :
    HasEnds (I.erase i) a b (m - 1) := by
  grind

/-- The part above `i` has the ends `i` and `b`. -/
theorem above (h : HasEnds I a b m) (hi : i ∈ between I a b) :
    HasEnds (above I i) i b (#(above I i) - 2) := by
  grind

/-- The part below `i` has the ends `a` and `i`. -/
theorem below (h : HasEnds I a b m) (hi : i ∈ between I a b) :
    HasEnds (below I i) a i (#(below I i) - 2) := by
  grind

/-- The degree is not negative. -/
theorem nonneg (h : HasEnds I a b m) : 0 ≤ m := by
  have : #({a, b} : Finset (Fin (n + 1))) ≤ #I := card_le_card (by grind)
  grind

/-- A subset of degree `0` consists of its ends. -/
theorem eq_pair (h : HasEnds I a b 0) : I = {a, b} := by
  symm; apply eq_of_subset_of_card_le <;> grind

/-- A subset of degree `0` has no element between its ends. -/
theorem between_eq_empty (h : HasEnds I a b 0) : between I a b = ∅ := by
  have := h.eq_pair; grind

/-- A subset of degree `1` consists of its ends and one more element. -/
theorem eq_triple (h : HasEnds I a b 1) (hi : i ∈ between I a b) : I = {a, i, b} := by
  symm; apply eq_of_subset_of_card_le
  · grind
  · have : #({a, i, b} : Finset (Fin (n + 1))) = 3 := card_eq_three.2 ⟨a, i, b, by grind⟩
    have := h.2.2.2.2; lia

/-- The degrees of the two parts of `I` add up to one less than the degree of `I`. -/
theorem degree_add (h : HasEnds I a b m) (hi : i ∈ between I a b) :
    (#(DGNerve.above I i) - 2 : ℤ) + (#(DGNerve.below I i) - 2) = m - 1 := by
  have := card_above_add_card_below (I := I) (i := i) (by grind); grind

/-- The part above `i` is a proper subset. -/
theorem above_ssubset (h : HasEnds I a b m) (hi : i ∈ between I a b) :
    DGNerve.above I i ⊂ I :=
  ⟨filter_subset _ _, fun hh => by have := hh h.1; grind⟩

/-- The part below `i` is a proper subset. -/
theorem below_ssubset (h : HasEnds I a b m) (hi : i ∈ between I a b) :
    DGNerve.below I i ⊂ I :=
  ⟨filter_subset _ _, fun hh => by have := hh h.2.1; grind⟩

/-- The image under a monotone map that is injective on the subset. -/
theorem image {l : ℕ} (α : Fin (l + 1) →o Fin (n + 1)) {J : Finset (Fin (l + 1))}
    {a b : Fin (l + 1)} (h : HasEnds J a b m) (hα : Set.InjOn α J) :
    HasEnds (J.image α) (α a) (α b) m := by
  grind [card_image_of_injOn, Set.InjOn, α.monotone h.2.2.1.le, OrderHom.monotone, Monotone]

end HasEnds

/-- Two elements form a subset of degree `0`. -/
theorem hasEnds_pair (h : a < b) : HasEnds {a, b} a b 0 :=
  ⟨by simp, by simp, h, by grind, by rw [card_pair h.ne]; rfl⟩

/-- Three elements form a subset of degree `1`. -/
theorem hasEnds_triple (h : a < i) (h' : i < b) : HasEnds {a, i, b} a b 1 := by
  refine ⟨by simp, by simp, h.trans h', by grind, ?_⟩
  rw [card_eq_three.2 ⟨a, i, b, by grind⟩]; rfl

/-- The numbering of a nonempty subset `I` of `Fin (n + 1)` by an initial ordinal. Its ends and its
degree are those of `I`. -/
theorem HasEnds.exists_orderHom (h : HasEnds I a b m) :
    ∃ (l : ℕ) (α : Fin (l + 1) →o Fin (n + 1)) (a' b' : Fin (l + 1)), Function.Injective α ∧
      univ.image α = I ∧ α a' = a ∧ α b' = b ∧ HasEnds univ a' b' m := by
  obtain ⟨l, hl⟩ : ∃ l, #I = l + 1 := ⟨#I - 1, by have := card_pos.2 ⟨a, h.1⟩; lia⟩
  let α := I.orderEmbOfFin hl
  have im : univ.image α = I := by
    apply coe_injective
    rw [coe_image, coe_univ, Set.image_univ]
    exact range_orderEmbOfFin I hl
  obtain ⟨a', -, ha⟩ := mem_image.1 (im.symm ▸ h.1 : a ∈ univ.image α)
  obtain ⟨b', -, hb⟩ := mem_image.1 (im.symm ▸ h.2.1 : b ∈ univ.image α)
  refine ⟨l, α.toOrderHom, a', b', α.injective, im, ha, hb, mem_univ _, mem_univ _,
    α.lt_iff_lt.1 (by rw [ha, hb]; exact h.2.2.1), fun j _ => ⟨α.le_iff_le.1 ?_, α.le_iff_le.1 ?_⟩,
    ?_⟩
  · rw [ha]; exact (h.2.2.2.1 _ (orderEmbOfFin_mem I hl j)).1
  · rw [hb]; exact (h.2.2.2.1 _ (orderEmbOfFin_mem I hl j)).2
  · have := h.2.2.2.2; simp; lia

section Image

variable {l : ℕ} {α : Fin (l + 1) →o Fin (n + 1)} {J : Finset (Fin (l + 1))}
  {s t : Fin (l + 1)}

/-- If `α` is not injective on `J`, then it takes the same value on two adjacent elements. -/
theorem exists_adjacent (hα : ¬ Set.InjOn α J) :
    ∃ s ∈ J, ∃ t ∈ J, s < t ∧ α s = α t ∧ ∀ i ∈ J, i ≤ s ∨ t ≤ i := by
  simp only [Set.InjOn, not_forall] at hα
  obtain ⟨s, hs, t, ht, est, hne⟩ := hα
  wlog hst : s < t generalizing s t
  · exact this t ht s hs est.symm (Ne.symm hne) (by grind)
  have hne' : {j ∈ J | s < j}.Nonempty := ⟨t, by grind⟩
  have hmin := mem_filter.1 (min'_mem _ hne')
  refine ⟨s, hs, _, hmin.1, hmin.2, le_antisymm (α.monotone hmin.2.le) ?_, fun i hi => ?_⟩
  · rw [est]; exact α.monotone (min'_le _ _ (by grind))
  · by_cases h : i ≤ s
    · exact Or.inl h
    · exact Or.inr (min'_le _ _ (by grind))

/-- Removing either of two elements with the same value does not change the image. -/
theorem image_erase_eq (hs : s ∈ J) (ht : t ∈ J) (hst : s ≠ t) (e : α s = α t) :
    (J.erase s).image α = (J.erase t).image α := by
  rw [show J.erase s = insert t (J \ {s, t}) by grind,
    show J.erase t = insert s (J \ {s, t}) by grind, image_insert, image_insert, e]

/-- For two elements with the same value, `α` is injective after removing one of them if and only
if it is injective after removing the other. -/
theorem injOn_erase_iff (hs : s ∈ J) (ht : t ∈ J) (hst : s ≠ t) (e : α s = α t) :
    Set.InjOn α (J.erase s) ↔ Set.InjOn α (J.erase t) := by
  rw [← card_image_iff, ← card_image_iff, image_erase_eq hs ht hst e, card_erase_of_mem hs,
    card_erase_of_mem ht]

/-- The operations on `J` commute with the image under a map that is injective on `J`. -/
theorem between_image {a b i : Fin (l + 1)} (ha : a ∈ J) (hb : b ∈ J) (hi : i ∈ J)
    (hα : Set.InjOn α J) :
    between (J.image α) (α a) (α b) = (between J a b).image α ∧
      above (J.image α) (α i) = (above J i).image α ∧
      below (J.image α) (α i) = (below J i).image α ∧
      (J.image α).erase (α i) = (J.erase i).image α := by
  have hm : ∀ x ∈ J, ∀ y ∈ J, x ≤ y ↔ α x ≤ α y := fun x hx y hy =>
    ⟨fun l => α.monotone l, fun l => le_of_not_gt fun l' =>
      l'.ne (hα hy hx (le_antisymm (α.monotone l'.le) l))⟩
  have hm' : ∀ x ∈ J, ∀ y ∈ J, x < y ↔ α x < α y := fun x hx y hy => by
    have := hm y hy x hx; grind
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext j <;> simp only [mem_filter, mem_image, mem_erase]
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, h1, h2⟩
      exact ⟨x, ⟨hx, (hm' _ ha _ hx).2 h1, (hm' _ hx _ hb).2 h2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hm' _ ha _ hx).1 h1, (hm' _ hx _ hb).1 h2⟩
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, h1⟩; exact ⟨x, ⟨hx, (hm _ hi _ hx).2 h1⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h1⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (hm _ hi _ hx).1 h1⟩
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, h1⟩; exact ⟨x, ⟨hx, (hm _ hx _ hi).2 h1⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h1⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (hm _ hx _ hi).1 h1⟩
  · constructor
    · rintro ⟨h1, x, hx, rfl⟩; exact ⟨x, ⟨fun e => h1 (by rw [e]), hx⟩, rfl⟩
    · rintro ⟨x, ⟨h1, hx⟩, rfl⟩; exact ⟨fun e => h1 (hα hx hi e), x, hx, rfl⟩

end Image

end HigherAlgebra.DGNerve
