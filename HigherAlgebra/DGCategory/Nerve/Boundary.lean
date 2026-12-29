module

public import HigherAlgebra.DGCategory.Basic
public import HigherAlgebra.DGCategory.Nerve.Subsets
import Mathlib.Tactic.Module

/-!
# The boundary of a family of morphisms

Let `D` be a differential graded category and let `X i` be objects for `i` in `Fin (n + 1)`. Take
elements `F I a b m` of degree `m` in `D.Map (X a) (X b)` for all subsets `I`. The boundary of `F`
at `I` is the alternating sum, over the elements `i` of `I` strictly between `a` and `b`, of the
element for `I` without `i` minus the composite of the elements for the parts of `I` above and
below `i`. A simplex of the differential graded nerve is a family whose differential is its
boundary.

The main result `diff_boundary` computes the differential of the boundary. If the elements for
the parts of `I` have the boundary as differential, then the differential of the boundary of `F` at
`I` only involves the defects of the elements for the subsets `I.erase i`. This is the formula
`d ∘ d = 0` for the boundary, and it is what makes horns extend to simplices.

To avoid proofs about degrees inside the formulas, `compose n g f` is the composite if the degrees
add up to `n`, and it is zero otherwise.
-/

@[expose] public section

open CategoryTheory Finset

universe w v u

namespace HigherAlgebra.DGCategory

open DGNerve

variable {k : Type u} [CommRing k] {C : Type w}

section Definitions

variable (D : DGCategory.{w, v} k C)

/-- The composite of `g` and `f` in degree `n`, or zero if the degrees do not add up to `n`. -/
def compose {X Y Z : C} {p q : ℤ} (n : ℤ) (g : (D.Map Y Z).X p) (f : (D.Map X Y).X q) :
    (D.Map X Z).X n :=
  if h : p + q = n then D.comp h g f else 0

/-- The differential of a morphism of degree `m`. -/
def diff {X Y : C} {m : ℤ} (f : (D.Map X Y).X m) : (D.Map X Y).X (m - 1) :=
  (D.Map X Y).d m (m - 1) f

/-- The boundary of a family of morphisms at a subset `I` with ends `a` and `b`. -/
def boundary {n : ℕ} (X : Fin (n + 1) → C)
    (F : ∀ (_ : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ), (D.Map (X a) (X b)).X m)
    (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : (D.Map (X a) (X b)).X (m - 1) :=
  ∑ i ∈ between I a b, signAt I i • (F (I.erase i) a b (m - 1) -
    D.compose (m - 1) (F (above I i) i b (#(above I i) - 2)) (F (below I i) a i (#(below I i) - 2)))

end Definitions

variable {D : DGCategory.{w, v} k C}

section Linear

variable {W X Y Z : C} {p q n : ℤ}

/-- The composite in the correct degree. -/
theorem compose_of (h : p + q = n) (g : (D.Map Y Z).X p) (f : (D.Map X Y).X q) :
    D.compose n g f = D.comp h g f :=
  dite_eq_left h

/-- The composite with zero on the right is zero. -/
@[simp] theorem compose_zero (g : (D.Map Y Z).X p) :
    D.compose n g (0 : (D.Map X Y).X q) = 0 := by
  simp [compose]

/-- The composite with zero on the left is zero. -/
@[simp] theorem zero_compose (f : (D.Map X Y).X q) :
    D.compose n (0 : (D.Map Y Z).X p) f = 0 := by
  simp [compose]

/-- Composition commutes with integer multiples on the right. -/
theorem compose_zsmul (z : ℤ) (g : (D.Map Y Z).X p) (f : (D.Map X Y).X q) :
    D.compose n g (z • f) = z • D.compose n g f := by
  by_cases h : p + q = n
  · rw [compose_of h, compose_of h, map_zsmul]
  · simp [compose, h]

/-- Composition commutes with integer multiples on the left. -/
theorem zsmul_compose (z : ℤ) (g : (D.Map Y Z).X p) (f : (D.Map X Y).X q) :
    D.compose n (z • g) f = z • D.compose n g f := by
  by_cases h : p + q = n
  · rw [compose_of h, compose_of h, map_zsmul]; rfl
  · simp [compose, h]

/-- Composition commutes with differences on the right. -/
theorem compose_sub (g : (D.Map Y Z).X p) (f f' : (D.Map X Y).X q) :
    D.compose n g (f - f') = D.compose n g f - D.compose n g f' := by
  by_cases h : p + q = n
  · rw [compose_of h, compose_of h, compose_of h, map_sub]
  · simp [compose, h]

/-- Composition commutes with differences on the left. -/
theorem sub_compose (g g' : (D.Map Y Z).X p) (f : (D.Map X Y).X q) :
    D.compose n (g - g') f = D.compose n g f - D.compose n g' f := by
  by_cases h : p + q = n
  · rw [compose_of h, compose_of h, compose_of h, map_sub]; rfl
  · simp [compose, h]

/-- Composition commutes with finite sums on the right. -/
theorem compose_sum {ι : Type*} (s : Finset ι) (g : (D.Map Y Z).X p) (f : ι → (D.Map X Y).X q) :
    D.compose n g (∑ i ∈ s, f i) = ∑ i ∈ s, D.compose n g (f i) := by
  by_cases h : p + q = n
  · rw [compose_of h, map_sum]
    exact sum_congr rfl fun i _ => (compose_of h _ _).symm
  · simp [compose, h]

/-- Composition commutes with finite sums on the left. -/
theorem sum_compose {ι : Type*} (s : Finset ι) (g : ι → (D.Map Y Z).X p) (f : (D.Map X Y).X q) :
    D.compose n (∑ i ∈ s, g i) f = ∑ i ∈ s, D.compose n (g i) f := by
  by_cases h : p + q = n
  · rw [compose_of h, map_sum, LinearMap.sum_apply]
    exact sum_congr rfl fun i _ => (compose_of h _ _).symm
  · simp [compose, h]

/-- Composition is associative if the degrees add up. -/
theorem compose_assoc {r s t : ℤ} (h1 : p + q = s) (h2 : q + r = t) (h3 : p + q + r = n)
    (h : (D.Map Y Z).X p) (g : (D.Map X Y).X q) (f : (D.Map W X).X r) :
    D.compose n (D.compose s h g) f = D.compose n h (D.compose t g f) := by
  rw [compose_of h1, compose_of h2, compose_of (by lia), compose_of (by lia)]
  exact D.assoc _ _ _ _ _ _ _

/-- The differential of zero is zero. -/
@[simp] theorem diff_zero : D.diff (0 : (D.Map X Y).X p) = 0 := by
  simp [diff]

/-- The differential commutes with finite sums. -/
theorem diff_sum {ι : Type*} (s : Finset ι) (f : ι → (D.Map X Y).X p) :
    D.diff (∑ i ∈ s, f i) = ∑ i ∈ s, D.diff (f i) :=
  map_sum ((D.Map X Y).d p (p - 1)).hom f s

/-- The differential commutes with differences. -/
theorem diff_sub (f g : (D.Map X Y).X p) : D.diff (f - g) = D.diff f - D.diff g :=
  map_sub ((D.Map X Y).d p (p - 1)).hom f g

/-- The differential commutes with integer multiples. -/
theorem diff_zsmul (z : ℤ) (f : (D.Map X Y).X p) : D.diff (z • f) = z • D.diff f :=
  map_zsmul ((D.Map X Y).d p (p - 1)).hom z f

/-- The Leibniz rule. -/
theorem diff_compose (h : p + q = n) (g : (D.Map Y Z).X p) (f : (D.Map X Y).X q) :
    D.diff (D.compose n g f) =
      D.compose (n - 1) (D.diff g) f + p.negOnePow • D.compose (n - 1) g (D.diff f) := by
  rw [compose_of h, compose_of (by lia : p - 1 + q = n - 1),
    compose_of (by lia : p + (q - 1) = n - 1)]
  exact D.leibniz h g f

end Linear

/-- A double sum vanishes if its terms are antisymmetric and zero on the diagonal. -/
private theorem sum_sum_eq_zero {ι A : Type*} [LinearOrder ι] [AddCommGroup A] (s : Finset ι)
    (R : ι → ι → A) (h0 : ∀ i ∈ s, R i i = 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → R i j + R j i = 0) : ∑ i ∈ s, ∑ j ∈ s, R i j = 0 := by
  rw [← sum_product']
  refine sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [mem_product] at hp
    rcases lt_trichotomy i j with l | rfl | l
    · exact h i hp.1 j hp.2 l
    · simp [h0 i hp.1]
    · rw [add_comm]; exact h j hp.2 i hp.1 l
  · rintro ⟨i, j⟩ hp hn e
    simp only [mem_product, Prod.mk.injEq] at hp e
    obtain ⟨rfl, -⟩ := e
    exact hn (h0 _ hp.1)
  · rintro ⟨i, j⟩ hp; simp only [mem_product] at hp ⊢; exact ⟨hp.2, hp.1⟩
  · rintro ⟨i, j⟩ _; rfl

section Boundary

variable {n : ℕ} (X : Fin (n + 1) → C)
  (F : ∀ (_ : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ), (D.Map (X a) (X b)).X m)

/-- The composite of two members of a family does not change if the subsets and the degrees are
replaced by equal ones. -/
theorem compose_congr {i a b : Fin (n + 1)} {S S' T T' : Finset (Fin (n + 1))} {p p' q q' r : ℤ}
    (h1 : S = S') (h2 : T = T') (h3 : p = p') (h4 : q = q') :
    D.compose r (F S i b p) (F T a i q) = D.compose r (F S' i b p') (F T' a i q') := by
  subst h1 h2 h3 h4; rfl

private theorem compose_compose_congr {i j a b : Fin (n + 1)}
    {S S' T T' U U' : Finset (Fin (n + 1))} {r t : ℤ} (h1 : S = S') (h2 : T = T') (h3 : U = U') :
    D.compose r (F S j b (#S - 2)) (D.compose t (F T i j (#T - 2)) (F U a i (#U - 2))) =
      D.compose r (F S' j b (#S' - 2))
        (D.compose t (F T' i j (#T' - 2)) (F U' a i (#U' - 2))) := by
  subst h1 h2 h3; rfl

/-- The boundary at `I` only depends on the members of the family for proper subsets of `I`. -/
theorem boundary_congr {F' : ∀ (_ : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ),
      (D.Map (X a) (X b)).X m} {I : Finset (Fin (n + 1))} {a b : Fin (n + 1)} {m : ℤ}
    (h : HasEnds I a b m)
    (hF : ∀ I' a b m, I' ⊂ I → HasEnds I' a b m → F I' a b m = F' I' a b m) :
    D.boundary X F I a b m = D.boundary X F' I a b m := by
  refine sum_congr rfl fun i hi => ?_
  rw [hF _ _ _ _ (erase_ssubset (by grind)) (h.erase hi), hF _ _ _ _ (h.above_ssubset hi)
    (h.above hi), hF _ _ _ _ (h.below_ssubset hi) (h.below hi)]

/-- A subset with two elements has boundary zero. -/
theorem boundary_zero {I : Finset (Fin (n + 1))} {a b : Fin (n + 1)} (h : HasEnds I a b 0) :
    D.boundary X F I a b 0 = 0 := by
  rw [boundary, h.between_eq_empty, sum_empty]

/-- The boundary at a subset with three elements. -/
theorem boundary_one {I : Finset (Fin (n + 1))} {a b i : Fin (n + 1)} (h : HasEnds I a b 1)
    (hi : i ∈ between I a b) :
    D.boundary X F I a b 1 =
      D.comp (add_zero 0) (F {i, b} i b 0) (F {a, i} a i 0) - F {a, b} a b 0 := by
  have hI := h.eq_triple hi
  have ne : a < i ∧ i < b := by grind
  have e1 : between I a b = {i} := by grind
  have e2 : signAt I i = -1 := by
    rw [signAt, show {j ∈ I | i < j} = {b} by grind]; rfl
  have e3 : above I i = {i, b} := by grind
  have e4 : below I i = {a, i} := by grind
  have e5 : I.erase i = {a, b} := by grind
  rw [boundary, e1, sum_singleton, e2, e3, e4, e5, compose_congr X F (r := 1 - 1) rfl rfl
    (show (#{i, b} - 2 : ℤ) = 0 by rw [card_pair ne.2.ne]; rfl)
    (show (#{a, i} - 2 : ℤ) = 0 by rw [card_pair ne.1.ne]; rfl), compose_of (by rfl),
    neg_smul, one_smul, neg_sub]
  rfl

/-- The boundary commutes with the image under a map that is injective on the subset. -/
theorem boundary_image {l : ℕ} (α : Fin (l + 1) →o Fin (n + 1))
    (G : ∀ (_ : Finset (Fin (l + 1))) (a b : Fin (l + 1)) (m : ℤ), (D.Map (X (α a)) (X (α b))).X m)
    {J : Finset (Fin (l + 1))} {a b : Fin (l + 1)} {q : ℤ} (h : HasEnds J a b q)
    (hα : Set.InjOn α J)
    (hG : ∀ I a b q, I ⊂ J → HasEnds I a b q → G I a b q = F (I.image α) (α a) (α b) q) :
    D.boundary (fun j => X (α j)) G J a b q = D.boundary X F (J.image α) (α a) (α b) q := by
  rw [boundary, boundary, (between_image h.1 h.2.1 h.1 hα).1,
    sum_image (fun x hx y hy e => hα (by grind) (by grind) e)]
  refine sum_congr rfl fun i hi => ?_
  have hiJ : i ∈ J := by grind
  obtain ⟨-, e2, e3, e4⟩ := between_image h.1 h.2.1 hiJ hα
  have c2 : #((above J i).image α) = #(above J i) :=
    card_image_of_injOn (hα.mono (by exact_mod_cast filter_subset _ _))
  have c3 : #((below J i).image α) = #(below J i) :=
    card_image_of_injOn (hα.mono (by exact_mod_cast filter_subset _ _))
  have e5 : signAt (J.image α) (α i) = signAt J i := by
    rw [signAt_eq_neg_pow hiJ, signAt_eq_neg_pow (mem_image_of_mem α hiJ), e2, c2]
  rw [e5, e2, e3, e4, c2, c3, hG _ _ _ _ (erase_ssubset hiJ) (h.erase hi),
    hG _ _ _ _ (h.above_ssubset hi) (h.above hi), hG _ _ _ _ (h.below_ssubset hi) (h.below hi)]

/-- The differential of the boundary at `I`. If the elements for the two parts of `I` at every
`i` have the boundary as differential, then the differential of the boundary is the alternating sum
of the differences between the differential and the boundary at the subsets `I.erase i`. -/
theorem diff_boundary {I : Finset (Fin (n + 1))} {a b : Fin (n + 1)} {m : ℤ}
    (h : HasEnds I a b m)
    (hu : ∀ i ∈ between I a b, D.diff (F (above I i) i b (#(above I i) - 2)) =
      D.boundary X F (above I i) i b (#(above I i) - 2))
    (hl : ∀ i ∈ between I a b, D.diff (F (below I i) a i (#(below I i) - 2)) =
      D.boundary X F (below I i) a i (#(below I i) - 2)) :
    D.diff (D.boundary X F I a b m) = ∑ i ∈ between I a b, signAt I i •
      (D.diff (F (I.erase i) a b (m - 1)) - D.boundary X F (I.erase i) a b (m - 1)) := by
  have hin : ∀ i ∈ between I a b, i ∈ I ∧ a < i ∧ i < b := by simp
  rw [← sub_eq_zero, boundary, diff_sum, ← sum_sub_distrib]
  -- `A i j` has `i` and `j` removed, `B i j` is cut at `j` with `i` removed, and `T i j` is the
  -- triple composite for the cuts at `i < j`
  let A (i j : Fin (n + 1)) := F ((I.erase i).erase j) a b (m - 1 - 1)
  let B (i j : Fin (n + 1)) := D.compose (m - 1 - 1)
    (F (above (I.erase i) j) j b (#(above (I.erase i) j) - 2))
    (F (below (I.erase i) j) a j (#(below (I.erase i) j) - 2))
  let T (i j : Fin (n + 1)) := D.compose (m - 1 - 1) (F (above I j) j b (#(above I j) - 2))
    (D.compose (#(below I j) - 2 - 1)
      (F (above (below I j) i) i j (#(above (below I j) i) - 2))
      (F (below I i) a i (#(below I i) - 2)))
  let R (i j : Fin (n + 1)) : (D.Map (X a) (X b)).X (m - 1 - 1) :=
    if i = j then 0 else signAt I i • (signAt (I.erase i) j • (A i j - B i j)) -
      (if i < j then signAt I i • (signAt (above I i) j • (B j i - T i j)) else 0) -
      (if j < i then
        signAt I i • ((-1 : ℤ) ^ #(above I i) • (signAt (below I i) j • (B j i - T j i))) else 0)
  have key : ∀ i ∈ between I a b, D.diff (signAt I i • (F (I.erase i) a b (m - 1) -
      D.compose (m - 1) (F (above I i) i b (#(above I i) - 2))
        (F (below I i) a i (#(below I i) - 2)))) -
      signAt I i • (D.diff (F (I.erase i) a b (m - 1)) - D.boundary X F (I.erase i) a b (m - 1)) =
      ∑ j ∈ between I a b, R i j := by
    intro i hi
    obtain ⟨hi1, hi2, hi3⟩ := hin i hi
    have h4 := h.degree_add hi
    have hsgn : ∀ y : (D.Map (X a) (X b)).X (m - 1 - 1),
        (#(above I i) - 2 : ℤ).negOnePow • y = (-1 : ℤ) ^ #(above I i) • y := by
      intro y
      rw [Int.negOnePow_sub, Int.negOnePow_even 2 (by decide)]; simp only [mul_one]
      rw [Int.negOnePow, zpow_natCast, Units.smul_def]; simp
    have e1 : D.boundary X F (I.erase i) a b (m - 1) = ∑ j ∈ between I a b,
        if i = j then 0 else signAt (I.erase i) j • (A i j - B i j) := by
      rw [boundary, show between (I.erase i) a b = {j ∈ between I a b | ¬ i = j} by grind,
        sum_filter]
      exact sum_congr rfl fun j _ => by split_ifs <;> rfl
    have e2 : D.compose (m - 1 - 1) (D.boundary X F (above I i) i b (#(above I i) - 2))
        (F (below I i) a i (#(below I i) - 2)) =
        ∑ j ∈ between I a b, if i < j then signAt (above I i) j • (B j i - T i j) else 0 := by
      rw [boundary, show between (above I i) i b = {j ∈ between I a b | i < j} by grind,
        sum_compose, sum_filter]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hj1, hj2, hj3⟩ := hin j hj
      split_ifs with hij
      · have u1 := card_above_add_card_below (I := above I i) (i := j) (by grind)
        have u2 := card_above_add_card_below (I := I) (i := j) (by grind)
        have u3 : below (above I i) j = above (below I j) i := by grind
        have u4 : above (above I i) j = above I j := by grind
        have u5 := card_above_add_card_below (I := below I j) (i := i) (by grind)
        have u6 : below (below I j) i = below I i := by grind
        have u7 : #((above I i).erase j) + 1 = #(above I i) := card_erase_add_one (by grind)
        have u8 := h.2.2.2.2
        have u9 := card_above_add_card_below (I := I) (i := i) (by grind)
        have u10 : above (I.erase j) i = (above I i).erase j := by grind
        have u11 : below (I.erase j) i = below I i := by grind
        rw [u3, u4] at u1; rw [u6] at u5
        rw [zsmul_compose, sub_compose]
        congr 2
        · exact compose_congr X F u10.symm u11.symm (by rw [u10]; lia) (by rw [u11])
        · rw [compose_assoc (t := #(below I j) - 2 - 1) (by rw [u3, u4]; lia) (by rw [u3]; lia)
            (by rw [u3, u4]; lia)]
          exact compose_compose_congr X F u4 u3 rfl
      · rfl
    have e3 : D.compose (m - 1 - 1) (F (above I i) i b (#(above I i) - 2))
        (D.boundary X F (below I i) a i (#(below I i) - 2)) =
        ∑ j ∈ between I a b, if j < i then signAt (below I i) j • (B j i - T j i) else 0 := by
      rw [boundary, show between (below I i) a i = {j ∈ between I a b | j < i} by grind,
        compose_sum, sum_filter]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hj1, hj2, hj3⟩ := hin j hj
      split_ifs with hij
      · have u7 : #((below I i).erase j) + 1 = #(below I i) := card_erase_add_one (by grind)
        have u10 : below (I.erase j) i = (below I i).erase j := by grind
        have u11 : above (I.erase j) i = above I i := by grind
        have u6 : below (below I i) j = below I j := by grind
        rw [compose_zsmul, compose_sub]
        congr 2
        · exact compose_congr X F u11.symm u10.symm (by rw [u11]) (by rw [u10]; lia)
        · exact compose_compose_congr X F rfl rfl u6
      · rfl
    rw [diff_zsmul, diff_sub, diff_compose h4, hu i hi, hl i hi, ← smul_sub, hsgn, e1, e2, e3,
      sub_sub_sub_cancel_left, smul_sum, smul_sub, smul_add, smul_sum, smul_sum, smul_sum,
      ← sub_sub, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [R]
    split_ifs <;> first | (exfalso; grind) | simp
  rw [sum_congr rfl key]
  refine sum_sum_eq_zero _ R (fun i _ => by simp [R]) fun i hi j hj hij => ?_
  obtain ⟨hi1, hi2, hi3⟩ := hin i hi
  obtain ⟨hj1, hj2, hj3⟩ := hin j hj
  have hA : A j i = A i j := by simp only [A, erase_right_comm]
  have s1 : signAt (I.erase i) j = signAt I j := by
    simp only [signAt]; congr 2; grind
  have s2 : signAt (I.erase j) i = -signAt I i := by
    have : {l ∈ I | i < l} = insert j {l ∈ I.erase j | i < l} := by grind
    simp only [signAt]; rw [this, card_insert_of_notMem (by simp), pow_succ]; simp
  have s3 : signAt (above I i) j = signAt I j := by
    simp only [signAt]; congr 2; grind
  have s4 : (-1 : ℤ) ^ #(above I j) * signAt (below I j) i = -signAt I i := by
    have t1 : {l ∈ I | i < l} = above I j ∪ ({l ∈ below I j | i < l}.erase j) := by grind
    have t2 : #({l ∈ below I j | i < l}.erase j) + 1 = #({l ∈ below I j | i < l}) :=
      card_erase_add_one (by grind)
    simp only [signAt]
    rw [t1, card_union_of_disjoint (by rw [disjoint_left]; grind), ← t2, pow_add, pow_succ]; ring
  simp only [R, hij.ne, hij.ne', hij, not_lt_of_gt hij, ite_true, ite_false, hA, s1, s2, s3]
  have s5 : ∀ y : (D.Map (X a) (X b)).X (m - 1 - 1),
      (-1 : ℤ) ^ #(above I j) • signAt (below I j) i • y = -signAt I i • y := fun y => by
    rw [smul_smul, s4]
  rw [s5]
  generalize signAt I i = p; generalize signAt I j = q
  module

end Boundary

end HigherAlgebra.DGCategory
