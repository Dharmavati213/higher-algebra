module

public import HigherAlgebra.DGCategory.Nerve.Boundary

/-!
# Families of morphisms indexed by subsets of an ordinal

Let `D` be a differential graded category with objects `C`. An element `x` of `D.Family n` consists
of objects `x.1 i` for `i` in `Fin (n + 1)` and of elements `x.2 I h` of degree `m` in
`D.Map (x.1 a) (x.1 b)` for the subsets `I` with ends `a < b` and `m` elements between them.
The family is coherent if the differential of every `x.2 I h` is the boundary of the family at `I`.
The coherent families are the simplices of the differential graded nerve.

A monotone map `α` acts on families by `D.pullback α`. The element of the new family at `J` is the
old one at the image of `J` if `α` is injective on `J`. It is an identity if `J` has two elements
with the same image, and it is zero in the other cases. We prove that this action is functorial and
that it preserves coherent families.

The elements `x.2 I h` depend on a proof `h`. For calculations we use `D.coeff x I a b m`, which
is `x.2 I h` if there is such a proof and zero otherwise. In the same way `pullbackCoeff α x` is
the coefficient of `D.pullback α x`, with a type that mentions only `x`.
-/

@[expose] public section

open CategoryTheory Finset

universe w v u

namespace HigherAlgebra.DGCategory

open DGNerve

variable {k : Type u} [CommRing k] {C : Type w}

section Definitions

variable (D : DGCategory.{w, v} k C)

/-- Objects `X i` for `i` in `Fin (n + 1)`, and an element of degree `m` in `D.Map (X a) (X b)` for
every subset with ends `a`, `b` and `m` elements between them. -/
abbrev Family (n : ℕ) : Type (max w v) :=
  Σ X : Fin (n + 1) → C, ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)} {m : ℤ},
    HasEnds I a b m → (D.Map (X a) (X b)).X m

/-- A family is coherent if the differential of its element at `I` is the alternating sum of the
elements at `I.erase i` minus the composites of the elements at the two parts of `I` cut at `i`.
Here `i` runs through the elements of `I` between the ends. -/
def IsCoherent {n : ℕ} (x : D.Family n) : Prop :=
  ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (h : HasEnds I a b m),
    (D.Map (x.1 a) (x.1 b)).d m (m - 1) (x.2 I h) =
      ∑ i : {i // i ∈ I ∧ a < i ∧ i < b}, (-1 : ℤ) ^ #{j ∈ I | i.1 < j} •
        (x.2 (I.erase i) (by grind : HasEnds _ a b (m - 1)) -
          D.comp (h.degree_add (i := i.1) (by grind))
            (x.2 {j ∈ I | i.1 ≤ j} (by grind : HasEnds _ i b _))
            (x.2 {j ∈ I | j ≤ i.1} (by grind : HasEnds _ a i _)))

open Classical in
/-- The action of a monotone map on families. -/
noncomputable def pullback {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : D.Family n) :
    D.Family m :=
  ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
    if hα : Set.InjOn α J then x.2 (J.image α) (h.image α hα)
    else if hJ : #J = 2 ∧ α a = α b then cast (by grind) (D.one (x.1 (α a)))
    else 0⟩

/-- The element of a family at `I`, or zero if `a`, `b` and `m` are not the ends and the degree of
`I`. -/
noncomputable def coeff {n : ℕ} (x : D.Family n) (I : Finset (Fin (n + 1))) (a b : Fin (n + 1))
    (m : ℤ) : (D.Map (x.1 a) (x.1 b)).X m :=
  if h : HasEnds I a b m then x.2 I h else 0

/-- The identity as a morphism between two equal objects. -/
def castOne (X Y : C) (m : ℤ) (h : X = Y ∧ m = 0) : (D.Map X Y).X m :=
  cast (by grind) (D.one X)

end Definitions

variable {D : DGCategory.{w, v} k C}

section CastOne

/-- Identities between equal objects are cycles. -/
theorem diff_castOne {X Y : C} {m : ℤ} (h : X = Y ∧ m = 0) : D.diff (D.castOne X Y m h) = 0 := by
  obtain ⟨rfl, rfl⟩ := h
  exact D.d_one X

variable {n : ℕ} {X : Fin (n + 1) → C}
  (F : ∀ (a b : Fin (n + 1)) (m : ℤ), (D.Map (X a) (X b)).X m)

/-- Composition with an identity between equal objects on the right. -/
theorem compose_castOne {a a' b : Fin (n + 1)} {m p q : ℤ} (h : a = a') (hq : q = 0) (hp : p = m)
    (h' : X a = X a' ∧ q = 0) :
    D.compose m (F a' b p) (D.castOne (X a) (X a') q h') = F a b m := by
  subst h hq hp
  rw [compose_of (add_zero p)]
  exact D.comp_one _

/-- Composition with an identity between equal objects on the left. -/
theorem castOne_compose {a b' b : Fin (n + 1)} {m p q : ℤ} (h : b' = b) (hp : p = 0) (hq : q = m)
    (h' : X b' = X b ∧ p = 0) :
    D.compose m (D.castOne (X b') (X b) p h') (F a b' q) = F a b m := by
  subst h hp hq
  rw [compose_of (zero_add q)]
  exact D.one_comp _

end CastOne

section Family

variable {n : ℕ}

/-- The coefficient at a subset with the correct ends and degree. -/
theorem coeff_of (x : D.Family n) {I : Finset (Fin (n + 1))} {a b : Fin (n + 1)} {m : ℤ}
    (h : HasEnds I a b m) : D.coeff x I a b m = x.2 I h :=
  dite_eq_left h

/-- A family is coherent exactly when its differential is its boundary. -/
theorem isCoherent_iff (x : D.Family n) : D.IsCoherent x ↔ ∀ I a b m, HasEnds I a b m →
    D.diff (D.coeff x I a b m) = D.boundary x.1 (D.coeff x) I a b m := by
  refine forall₅_congr fun I a b m h => ?_
  rw [coeff_of _ h, diff]
  apply Eq.congr rfl
  rw [boundary, ← Finset.sum_coe_sort (between I a b)]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun i => ?_
  have hi : i.1 ∈ between I a b := by grind
  change _ = signAt I i.1 • (D.coeff x (I.erase i.1) a b (m - 1) -
    D.compose (m - 1) (D.coeff x (above I i.1) i.1 b (#(above I i.1) - 2))
      (D.coeff x (below I i.1) a i.1 (#(below I i.1) - 2)))
  rw [coeff_of _ (h.erase hi), coeff_of _ (h.above hi), coeff_of _ (h.below hi),
    compose_of (h.degree_add hi)]

/-- Families are equal if their objects and their elements are equal. -/
theorem family_ext {x y : D.Family n} (h : x.1 = y.1)
    (h' : ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (s : HasEnds I a b m),
      HEq (x.2 I s) (y.2 I s)) : x = y := by
  obtain ⟨X, f⟩ := x
  obtain ⟨Y, g⟩ := y
  obtain rfl : X = Y := h
  exact Sigma.ext rfl (heq_of_eq (by funext I a b m s; exact eq_of_heq (h' I a b m s)))

/-- Equal families have equal elements, at equal subsets with equal ends. -/
theorem heq_snd {x y : D.Family n} (h : x = y) {I I' : Finset (Fin (n + 1))}
    {a b a' b' : Fin (n + 1)} {m : ℤ} (s : HasEnds I a b m) (s' : HasEnds I' a' b' m)
    (h1 : I = I') (h2 : a = a') (h3 : b = b') : HEq (x.2 I s) (y.2 I' s') := by
  subst h h1 h2 h3; rfl

end Family

section Pullback

variable {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : D.Family n)

/-- The element of `D.pullback α x` at a subset on which `α` is injective. -/
theorem pullback_snd_of_injOn {J : Finset (Fin (m + 1))} {a b : Fin (m + 1)} {q : ℤ}
    (h : HasEnds J a b q) (hα : Set.InjOn α J) :
    (D.pullback α x).2 J h = x.2 (J.image α) (h.image α hα) :=
  dite_eq_left hα

/-- The coefficients of `D.pullback α x`, with a type that mentions only the objects of `x`. -/
noncomputable def pullbackCoeff (J : Finset (Fin (m + 1))) (a b : Fin (m + 1)) (q : ℤ) :
    (D.Map (x.1 (α a)) (x.1 (α b))).X q :=
  D.coeff (D.pullback α x) J a b q

variable {J : Finset (Fin (m + 1))} {a b : Fin (m + 1)} {q : ℤ}

/-- The coefficient at a subset on which `α` is injective. -/
theorem pullbackCoeff_of_injOn (h : HasEnds J a b q) (hα : Set.InjOn α J) :
    pullbackCoeff α x J a b q = D.coeff x (J.image α) (α a) (α b) q := by
  rw [pullbackCoeff, coeff_of _ h, coeff_of _ (h.image α hα)]
  exact dite_eq_left hα

/-- The coefficient at a pair with the same image is an identity. -/
theorem pullbackCoeff_of_eq (h : HasEnds J a b q) (e : α a = α b) (hq : q = 0) :
    pullbackCoeff α x J a b q = D.castOne (x.1 (α a)) (x.1 (α b)) q ⟨by rw [e], hq⟩ := by
  rw [pullbackCoeff, coeff_of _ h]
  exact (dite_eq_right fun hh => h.2.2.1.ne (hh h.1 h.2.1 e)).trans
    (dite_eq_left ⟨by have := h.2.2.2.2; lia, e⟩)

/-- The other coefficients at subsets on which `α` is not injective are zero. -/
theorem pullbackCoeff_eq_zero (hα : ¬ Set.InjOn α J) (hq : ¬ (α a = α b ∧ q = 0)) :
    pullbackCoeff α x J a b q = 0 := by
  by_cases h : HasEnds J a b q
  · rw [pullbackCoeff, coeff_of _ h]
    exact (dite_eq_right hα).trans
      (dite_eq_right fun hh => hq ⟨hh.2, by have := h.2.2.2.2; lia⟩)
  · exact dite_eq_right h

variable {α x} in
/-- The element of `D.pullback α x` at `J` as a coefficient. -/
theorem pullback_snd (h : HasEnds J a b q) : (D.pullback α x).2 J h = pullbackCoeff α x J a b q :=
  (coeff_of _ h).symm

/-- The identity map acts as the identity. -/
theorem pullback_id : D.pullback OrderHom.id x = x := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext I a b m h
  rw [pullback_snd h, ← coeff_of x h]
  refine (pullbackCoeff_of_injOn OrderHom.id x h Function.injective_id.injOn).trans ?_
  exact congrArg (fun I => D.coeff x I a b m) (by ext; simp)

/-- The action of a composite of monotone maps. -/
theorem pullback_comp {l : ℕ} (β : Fin (l + 1) →o Fin (m + 1)) :
    D.pullback (α.comp β) x = D.pullback β (D.pullback α x) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext J a b q h
  rw [pullback_snd h, pullback_snd h]
  change pullbackCoeff (α.comp β) x J a b q = pullbackCoeff β (D.pullback α x) J a b q
  by_cases h1 : Set.InjOn β J
  · rw [pullbackCoeff_of_injOn β _ h h1]
    change pullbackCoeff (α.comp β) x J a b q = pullbackCoeff α x (J.image β) (β a) (β b) q
    by_cases h2 : Set.InjOn α (J.image β)
    · rw [pullbackCoeff_of_injOn α x (h.image β h1) h2, pullbackCoeff_of_injOn (α.comp β) x h (by
        rw [coe_image] at h2; exact h2.comp h1 (Set.mapsTo_image _ _))]
      exact congrArg (fun I => D.coeff x I _ _ q) (by rw [image_image]; rfl)
    · have h3 : ¬ Set.InjOn (α.comp β) J := fun hh => h2 (by
        rw [coe_image]; rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ e
        rw [hh hi hj e])
      by_cases h4 : α (β a) = α (β b) ∧ q = 0
      · rw [pullbackCoeff_of_eq α x (h.image β h1) h4.1 h4.2,
          pullbackCoeff_of_eq (α.comp β) x h h4.1 h4.2]
        rfl
      · rw [pullbackCoeff_eq_zero α x h2 h4]
        exact pullbackCoeff_eq_zero (α.comp β) x h3 h4
  · have h3 : ¬ Set.InjOn (α.comp β) J := fun hh => h1 fun i hi j hj e =>
      hh hi hj (congrArg α e)
    by_cases h4 : β a = β b ∧ q = 0
    · rw [pullbackCoeff_of_eq β _ h h4.1 h4.2,
        pullbackCoeff_of_eq (α.comp β) x h (congrArg α h4.1) h4.2]
      rfl
    · rw [pullbackCoeff_eq_zero β _ h1 h4]
      refine pullbackCoeff_eq_zero (α.comp β) x h3 fun ⟨_, h6⟩ => h1 ?_
      subst h6
      have h7 : β a ≠ β b := fun hh => h4 ⟨hh, rfl⟩
      intro i hi j hj e
      rw [h.eq_pair] at hi hj
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      grind

end Pullback

section Coherent

variable {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : D.Family n)
  {J : Finset (Fin (m + 1))} {a b : Fin (m + 1)} {q : ℤ}

/-- The term for `i` in the boundary of `D.pullback α x` at `J`, without the sign. -/
private noncomputable def term (J : Finset (Fin (m + 1))) (a b : Fin (m + 1)) (q : ℤ)
    (i : Fin (m + 1)) : (D.Map (x.1 (α a)) (x.1 (α b))).X (q - 1) :=
  pullbackCoeff α x (J.erase i) a b (q - 1) -
    D.compose (q - 1) (pullbackCoeff α x (above J i) i b (#(above J i) - 2))
      (pullbackCoeff α x (below J i) a i (#(below J i) - 2))

/-- If `α` is constant on `J`, all terms are zero. -/
private theorem term_eq_zero_of_eq (h : HasEnds J a b q) (e : α a = α b) {i : Fin (m + 1)}
    (hi : i ∈ between J a b) : term α x J a b q i = 0 := by
  obtain ⟨hi1, hi2, hi3⟩ : i ∈ J ∧ a < i ∧ i < b := by simpa using hi
  have mid : α i = α a := le_antisymm (by rw [e]; exact α.monotone hi3.le) (α.monotone hi2.le)
  have h1 := h.erase hi; have h2 := h.above hi; have h3 := h.below hi; have h4 := h.degree_add hi
  have := h2.nonneg; have := h3.nonneg
  rw [term, sub_eq_zero]
  by_cases hq1 : q = 1
  · subst hq1
    have a1 : (#(above J i) - 2 : ℤ) = 0 := by lia
    have a2 : (#(below J i) - 2 : ℤ) = 0 := by lia
    rw [pullbackCoeff_of_eq α x h1 e rfl, pullbackCoeff_of_eq α x h2 (by rw [mid, e]) a1,
      pullbackCoeff_of_eq α x h3 mid.symm a2]
    have := castOne_compose (D := D) (X := x.1) (a := α a) (b' := α i) (b := α b) (m := 1 - 1)
      (p := #(above J i) - 2) (q := #(below J i) - 2)
      (fun a b m => if h : a = b ∧ m = 0 then
        D.castOne (x.1 a) (x.1 b) m ⟨by rw [h.1], h.2⟩ else 0)
      (by rw [mid, e]) a1 (by rw [a2]; rfl) ⟨by rw [mid, e], a1⟩
    rw [dite_eq_left ⟨mid.symm, a2⟩, dite_eq_left ⟨e, rfl⟩] at this
    exact this.symm
  · rw [pullbackCoeff_eq_zero α x (fun hh => h1.2.2.1.ne (hh h1.1 h1.2.1 e)) (by lia)]
    by_cases a1 : (#(above J i) - 2 : ℤ) = 0
    · rw [pullbackCoeff_eq_zero α x (J := below J i)
        (fun hh => hi2.ne (hh h3.1 h3.2.1 mid.symm)) (by lia), compose_zero]
    · rw [pullbackCoeff_eq_zero α x (J := above J i)
        (fun hh => hi3.ne (hh h2.1 h2.2.1 (mid.trans e))) (by lia), zero_compose]

variable {s t : Fin (m + 1)} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) (est : α s = α t)
  (hadj : ∀ i ∈ J, i ≤ s ∨ t ≤ i)

include hs ht hst est hadj

/-- If `α` takes the same value on the adjacent elements `s` and `t` of `J`, then the terms for the
other elements are zero. -/
private theorem term_eq_zero_of_ne (h : HasEnds J a b q) (e : α a ≠ α b) {i : Fin (m + 1)}
    (hi : i ∈ between J a b) (his : i ≠ s) (hit : i ≠ t) : term α x J a b q i = 0 := by
  obtain ⟨hi1, hi2, hi3⟩ : i ∈ J ∧ a < i ∧ i < b := by simpa using hi
  have hsub : ∀ I : Finset (Fin (m + 1)), s ∈ I → t ∈ I → ¬ Set.InjOn α I := fun I h1 h2 hh =>
    hst.ne (hh h1 h2 est)
  rw [term, pullbackCoeff_eq_zero α x (hsub _ (by grind) (by grind)) (by tauto), zero_sub,
    neg_eq_zero]
  rcases hadj i hi1 with h5 | h5
  · rw [pullbackCoeff_eq_zero α x (J := above J i) (hsub _ (by grind) (by grind)), zero_compose]
    rintro ⟨h6, h7⟩
    have := card_le_card (show ({i, s, t} : Finset _) ⊆ above J i by grind)
    grind
  · rw [pullbackCoeff_eq_zero α x (J := below J i) (hsub _ (by grind) (by grind)), compose_zero]
    rintro ⟨h6, h7⟩
    have := card_le_card (show ({i, s, t} : Finset _) ⊆ below J i by grind)
    grind

/-- If `s` is the least element of `J`, then the term for `t` is zero. -/
private theorem term_eq_zero_left (h : HasEnds J a b q) (e : α a ≠ α b) (hsa : s = a)
    (hi : t ∈ between J a b) : term α x J a b q t = 0 := by
  subst hsa
  obtain ⟨hi1, hi2, hi3⟩ : t ∈ J ∧ s < t ∧ t < b := by simpa using hi
  have h2 := h.above hi; have h4 := h.degree_add hi
  have l2 : (#(below J t) - 2 : ℤ) = 0 := by
    rw [show below J t = {s, t} by grind, card_pair hi2.ne]; rfl
  have l4 : above J t = J.erase s := by grind
  have hinj := injOn_erase_iff hs ht hst.ne est
  rw [term, pullbackCoeff_of_eq α x (h.below hi) est l2, sub_eq_zero]
  by_cases hj : Set.InjOn α (above J t)
  · rw [pullbackCoeff_of_injOn α x h2 hj,
      pullbackCoeff_of_injOn α x (h.erase hi) (hinj.1 (l4 ▸ hj)),
      compose_castOne (fun a b m => D.coeff x ((above J t).image α) a b m) est l2 (by lia), l4,
      image_erase_eq hs ht hst.ne est]
  · rw [pullbackCoeff_eq_zero α x (J := above J t) hj (fun hh => e (est.trans hh.1)),
      zero_compose, pullbackCoeff_eq_zero α x (J := J.erase t)
        (fun hh => hj (by rw [l4]; exact hinj.2 hh)) (by tauto)]

/-- If `t` is the greatest element of `J`, then the term for `s` is zero. -/
private theorem term_eq_zero_right (h : HasEnds J a b q) (e : α a ≠ α b) (htb : t = b)
    (hi : s ∈ between J a b) : term α x J a b q s = 0 := by
  subst htb
  obtain ⟨hi1, hi2, hi3⟩ : s ∈ J ∧ a < s ∧ s < t := by simpa using hi
  have h3 := h.below hi; have h4 := h.degree_add hi
  have l2 : (#(above J s) - 2 : ℤ) = 0 := by
    rw [show above J s = {s, t} by grind, card_pair hi3.ne]; rfl
  have l4 : below J s = J.erase t := by grind
  have hinj := injOn_erase_iff hs ht hst.ne est
  rw [term, pullbackCoeff_of_eq α x (h.above hi) est l2, sub_eq_zero]
  by_cases hj : Set.InjOn α (below J s)
  · rw [pullbackCoeff_of_injOn α x h3 hj,
      pullbackCoeff_of_injOn α x (h.erase hi) (hinj.2 (l4 ▸ hj)),
      castOne_compose (fun a b m => D.coeff x ((below J s).image α) a b m) est l2 (by lia), l4,
      image_erase_eq hs ht hst.ne est]
  · rw [pullbackCoeff_eq_zero α x (J := below J s) hj (fun hh => e (hh.1.trans est)),
      compose_zero, pullbackCoeff_eq_zero α x (J := J.erase s)
        (fun hh => hj (by rw [l4]; exact hinj.1 hh)) (by tauto)]

/-- If `s` and `t` both lie between the ends, then the terms for `s` and `t` cancel. -/
private theorem term_add_term (h : HasEnds J a b q) (e : α a ≠ α b) (hsi : s ∈ between J a b)
    (hti : t ∈ between J a b) :
    signAt J s • term α x J a b q s + signAt J t • term α x J a b q t = 0 := by
  have hsub : ∀ I : Finset (Fin (m + 1)), s ∈ I → t ∈ I → ¬ Set.InjOn α I := fun I h1 h2 hh =>
    hst.ne (hh h1 h2 est)
  have hinj := injOn_erase_iff hs ht hst.ne est
  have z1 : pullbackCoeff α x (above J s) s b (#(above J s) - 2) = 0 :=
    pullbackCoeff_eq_zero α x (hsub _ (by grind) (by grind)) (fun hh => by
      have := card_le_card (show ({s, t, b} : Finset _) ⊆ above J s by grind)
      grind)
  have z2 : pullbackCoeff α x (below J t) a t (#(below J t) - 2) = 0 :=
    pullbackCoeff_eq_zero α x (hsub _ (by grind) (by grind)) (fun hh => by
      have := card_le_card (show ({a, s, t} : Finset _) ⊆ below J t by grind)
      grind)
  have z3 : pullbackCoeff α x (J.erase s) a b (q - 1) =
      pullbackCoeff α x (J.erase t) a b (q - 1) := by
    by_cases hj : Set.InjOn α (J.erase s)
    · rw [pullbackCoeff_of_injOn α x (h.erase hsi) hj,
        pullbackCoeff_of_injOn α x (h.erase hti) (hinj.1 hj), image_erase_eq hs ht hst.ne est]
    · rw [pullbackCoeff_eq_zero α x hj (by tauto),
        pullbackCoeff_eq_zero α x (J := J.erase t) (fun hh => hj (hinj.2 hh)) (by tauto)]
  have z4 : signAt J s = -signAt J t := by
    rw [signAt, show {j ∈ J | s < j} = insert t {j ∈ J | t < j} by grind,
      card_insert_of_notMem (by simp), pow_succ]
    simp [signAt]
  rw [term, term, z1, z2, z3, z4, zero_compose, compose_zero, sub_zero, neg_smul, neg_add_cancel]

omit hs ht hst est hadj

variable {x} in
/-- The action of monotone maps preserves coherent families. -/
theorem IsCoherent.pullback (hx : D.IsCoherent x) : D.IsCoherent (D.pullback α x) := by
  rw [isCoherent_iff] at hx ⊢
  intro J a b q h
  change D.diff (pullbackCoeff α x J a b q) =
    D.boundary (fun j => x.1 (α j)) (pullbackCoeff α x) J a b q
  by_cases hα : Set.InjOn α J
  · refine Eq.trans ?_ (boundary_image x.1 (D.coeff x) α (pullbackCoeff α x) h hα ?_).symm
    · rw [pullbackCoeff_of_injOn α x h hα]; exact hx _ _ _ _ (h.image α hα)
    · intro I a b q hI hs
      exact pullbackCoeff_of_injOn α x hs (hα.mono (by exact_mod_cast hI.1))
  have hb : D.boundary (fun j => x.1 (α j)) (pullbackCoeff α x) J a b q =
    ∑ i ∈ between J a b, signAt J i • term α x J a b q i := rfl
  by_cases e : α a = α b
  · trans 0
    · by_cases hq : q = 0
      · rw [pullbackCoeff_of_eq α x h e hq]
        exact diff_castOne _
      · rw [pullbackCoeff_eq_zero α x hα (by tauto), diff_zero]
    · rw [hb]
      exact (sum_eq_zero fun i hi => by rw [term_eq_zero_of_eq α x h e hi, smul_zero]).symm
  · rw [pullbackCoeff_eq_zero α x hα (by tauto), diff_zero, hb]
    obtain ⟨s, hs, t, ht, hst, est, hadj⟩ := exists_adjacent hα
    have others : ∀ i ∈ between J a b, i ≠ s → i ≠ t → signAt J i • term α x J a b q i = 0 :=
      fun i hi his hit => by
        rw [term_eq_zero_of_ne α x hs ht hst est hadj h e hi his hit, smul_zero]
    symm
    by_cases hsa : s = a
    · refine sum_eq_zero fun i hi => ?_
      by_cases hit : i = t
      · subst hit
        rw [term_eq_zero_left α x hs ht hst est hadj h e hsa hi, smul_zero]
      · exact others i hi (by grind) hit
    by_cases htb : t = b
    · refine sum_eq_zero fun i hi => ?_
      by_cases his : i = s
      · subst his
        rw [term_eq_zero_right α x hs ht hst est hadj h e htb hi, smul_zero]
      · exact others i hi his (by grind)
    have hsi : s ∈ between J a b := by grind
    have hti : t ∈ between J a b := by grind
    rw [sum_eq_add_of_mem s t hsi hti hst.ne fun i hi hh => others i hi hh.1 hh.2]
    exact term_add_term α x hs ht hst est hadj h e hsi hti

end Coherent

end HigherAlgebra.DGCategory
