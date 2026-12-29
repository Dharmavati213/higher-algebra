module

public import HigherAlgebra.DoldKan.SimplexFamily
import Mathlib.Tactic.LinearCombination

/-!
# Families on the subsets that contain the last vertex

Let `M` be a chain complex of modules indexed by the integers. A cone family of `M` consists of an
element of degree `m` for every subset of `Fin (n + 2)` that contains the last element and has
`m + 1` other elements. It is coherent if the negative of the differential of the element at `I` is
the alternating sum of the elements at `I.erase i`, where `i` runs through the elements of `I`
before the last one. For `m = 0` the differential has to be zero.

An injective monotone map `α : ⦋m⦌ ⟶ ⦋n⦌` gives the subset `cone α`, which consists of the image of
`α` and the last element. All subsets in question have this form for a unique `α`. This file shows
that coherent cone families are the same as normalized families on the simplex `Δ[n]`, see
`ConeFamily.equiv`. The element at `cone α` is multiplied by the sign `(-1) ^ (m * (m - 1) / 2)`.
-/

@[expose] public section

open CategoryTheory Finset
open scoped Simplicial

universe v u

namespace HigherAlgebra.DoldKan

section Cone

/-- The subset `I` contains the last element and has `m + 1` other elements, with `m ≥ 0`. -/
abbrev IsCone {n : ℕ} (I : Finset (Fin (n + 2))) (m : ℤ) : Prop :=
  0 ≤ m ∧ Fin.last (n + 1) ∈ I ∧ #I = m + 2

/-- The image of a map together with the last element. -/
abbrev cone {m n : ℕ} (α : Fin (m + 1) → Fin (n + 1)) : Finset (Fin (n + 2)) :=
  insert (Fin.last (n + 1)) (univ.image fun i => (α i).castSucc)

/-- The number of elements of `I` between `i` and the last element. -/
abbrev countAfter {n : ℕ} (I : Finset (Fin (n + 2))) (i : Fin (n + 2)) : ℕ :=
  #{j ∈ I | i < j ∧ j < Fin.last (n + 1)}

variable {m n : ℕ}

/-- The subset `cone α` of an injective map `α`. -/
theorem isCone_cone {α : Fin (m + 1) → Fin (n + 1)} (h : Function.Injective α) :
    IsCone (cone α) (m : ℤ) := by
  refine ⟨by lia, mem_insert_self _ _, ?_⟩
  rw [card_insert_of_notMem (by simp), card_image_of_injective univ
    (f := fun i => (α i).castSucc) fun a b hh => h (Fin.castSucc_injective _ hh)]
  simp; ring

/-- The full subset has degree `n`. -/
theorem isCone_univ (n : ℕ) : IsCone (univ : Finset (Fin (n + 2))) (n : ℤ) :=
  ⟨by lia, mem_univ _, by rw [card_univ, Fintype.card_fin]; rfl⟩

/-- A subset without the last element is the image of a subset under `Fin.castSucc`. -/
theorem exists_image_castSucc_eq {J : Finset (Fin (n + 2))} (hJ : Fin.last (n + 1) ∉ J) :
    ∃ J' : Finset (Fin (n + 1)), J'.image Fin.castSucc = J := by
  refine ⟨J.preimage Fin.castSucc (Fin.castSucc_injective _).injOn, ?_⟩
  rw [image_preimage, filter_eq_self]
  exact fun j hj => Fin.exists_castSucc_eq.2 fun e => hJ (e ▸ hj)

/-- Every subset that contains the last element is a cone. -/
theorem IsCone.exists_cone_eq {I : Finset (Fin (n + 2))} (h : IsCone I (m : ℤ)) :
    ∃ α : Fin (m + 1) →o Fin (n + 1), Function.Injective α ∧ cone α = I := by
  obtain ⟨J, hJ⟩ := exists_image_castSucc_eq (notMem_erase (Fin.last (n + 1)) I)
  have hc : #J = m + 1 := by
    have h1 := card_image_of_injective J (Fin.castSucc_injective (n + 1))
    have h2 := card_erase_add_one h.2.1
    have := h.2.2
    rw [← hJ] at h2; lia
  refine ⟨(J.orderEmbOfFin hc).toOrderHom, (J.orderEmbOfFin hc).injective, ?_⟩
  have h3 : univ.image (J.orderEmbOfFin hc) = J := by
    apply coe_injective; rw [coe_image, coe_univ, Set.image_univ]; exact range_orderEmbOfFin J hc
  have h4 : (univ.image fun i => ((J.orderEmbOfFin hc).toOrderHom i).castSucc) =
      J.image Fin.castSucc := by
    conv_rhs => rw [← h3, image_image]
    rfl
  rw [cone, h4, hJ, insert_erase h.2.1]

/-- An injective monotone map is determined by its cone. -/
theorem cone_injective {α β : Fin (m + 1) →o Fin (n + 1)} (h : Function.Injective α)
    (h' : Function.Injective β) (e : cone α = cone β) : α = β := by
  refine OrderHom.ext _ _ ((StrictMono.range_inj_of_wellFoundedLT
    (α.monotone.strictMono_of_injective h) (β.monotone.strictMono_of_injective h')).1 ?_)
  have key : ∀ γ : Fin (m + 1) →o Fin (n + 1),
      Set.range γ = {i | i.castSucc ∈ cone γ} := fun γ => by
    ext i; simp [Fin.castSucc_ne_last]
  rw [key, key, e]

/-- Removing the element of `i` from a cone gives the cone of the `i`-th face. -/
theorem cone_erase {α : Fin (m + 2) → Fin (n + 1)} (h : Function.Injective α) (i : Fin (m + 2)) :
    (cone α).erase (α i).castSucc = cone (α ∘ i.succAbove) := by
  ext j
  simp only [cone, mem_erase, mem_insert, mem_image, mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨h1, rfl | ⟨l, rfl⟩⟩
    · exact Or.inl rfl
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (x := l) (y := i) fun e => h1 (by rw [e])
      exact Or.inr ⟨l, rfl⟩
  · rintro (rfl | ⟨l, rfl⟩)
    · exact ⟨(Fin.castSucc_lt_last _).ne', Or.inl rfl⟩
    · exact ⟨fun e => Fin.succAbove_ne i l (h (Fin.castSucc_injective _ e)), Or.inr ⟨_, rfl⟩⟩

private theorem countAfter_cone {α : Fin (m + 2) →o Fin (n + 1)} (h : Function.Injective α)
    (i : Fin (m + 2)) : countAfter (cone α) (α i).castSucc = m + 1 - i := by
  have hs : StrictMono α := α.monotone.strictMono_of_injective h
  have : {j ∈ cone α | (α i).castSucc < j ∧ j < Fin.last (n + 1)} =
      (Finset.Ioi i).image fun l => (α l).castSucc := by
    ext j
    simp only [cone, mem_filter, mem_insert, mem_image, mem_univ, true_and, mem_Ioi]
    constructor
    · rintro ⟨rfl | ⟨l, rfl⟩, h1, h2⟩
      · exact absurd h2 (lt_irrefl _)
      · exact ⟨l, hs.lt_iff_lt.1 h1, rfl⟩
    · rintro ⟨l, h1, rfl⟩
      exact ⟨Or.inr ⟨l, rfl⟩, hs h1, Fin.castSucc_lt_last _⟩
  rw [countAfter, this, card_image_of_injective _ fun a b hh => h (Fin.castSucc_injective _ hh),
    Fin.card_Ioi]
  lia

private theorem sum_cone {A : Type*} [AddCommGroup A] (F : Finset (Fin (n + 2)) → A)
    {α : Fin (m + 2) →o Fin (n + 1)} (h : Function.Injective α) :
    ∑ i ∈ cone α with i < Fin.last (n + 1),
        (-1 : ℤ) ^ countAfter (cone α) i • F ((cone α).erase i) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (m + 1 - i : ℕ) • F (cone (α ∘ i.succAbove)) := by
  have : {i ∈ cone α | i < Fin.last (n + 1)} = univ.image fun i => (α i).castSucc := by
    rw [cone, filter_insert, ite_eq_right (lt_irrefl _), filter_eq_self]
    simp [Fin.castSucc_lt_last]
  rw [this, sum_image fun a _ b _ hh => h (Fin.castSucc_injective _ hh)]
  exact sum_congr rfl fun i _ => by rw [countAfter_cone h, cone_erase h]

end Cone

section Sign

/-- The sign `(-1) ^ (m * (m - 1) / 2)`. -/
abbrev coneSign (m : ℕ) : ℤ := (-1) ^ (m * (m - 1) / 2)

/-- The square of the sign is one. -/
theorem coneSign_mul_self (m : ℕ) : coneSign m * coneSign m = 1 := by
  rw [coneSign, ← mul_pow]; simp

private theorem coneSign_succ (m i : ℕ) (h : i ≤ m + 1) :
    coneSign (m + 1) * -(-1) ^ (m + 1 - i) = (-1) ^ i * coneSign m := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
  have h1 : (-1 : ℤ) ^ m = - ((-1) ^ i * (-1) ^ j) := by
    have : (-1 : ℤ) ^ (m + 1) = (-1) ^ (i + j) := by rw [hj]
    rw [pow_succ, pow_add] at this; linarith
  have h2 : (-1 : ℤ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  have h3 : coneSign (m + 1) = coneSign m * (-1) ^ m := by
    rw [coneSign, coneSign, ← pow_add, Nat.triangle_succ]
  rw [h3, show m + 1 - i = j by lia, h1]
  linear_combination (-1) ^ i * coneSign m * h2

end Sign

variable {k : Type u} [Ring k] (M : ChainComplex (ModuleCat.{v} k) ℤ)

/-- Elements of degree `m` in `M` for all subsets that contain the last element and have `m + 1`
other elements. -/
abbrev ConeFamily (n : ℕ) : Type v :=
  ∀ (I : Finset (Fin (n + 2))) {m : ℤ}, IsCone I m → M.X m

namespace ConeFamily

variable {M} {n : ℕ} (f : ConeFamily M n)

/-- The negative of the differential of the element at `I` is the alternating sum of the elements at
`I.erase i` for the elements `i` before the last one, and it is zero in degree `0`. -/
def IsCoherent : Prop :=
  ∀ (I : Finset (Fin (n + 2))) (m : ℤ) (h : IsCone I m),
    -M.d m (m - 1) (f I h) =
      if h₀ : m = 0 then 0
      else ∑ i : {i // i ∈ I ∧ i < Fin.last (n + 1)},
        (-1 : ℤ) ^ #{j ∈ I | i.1 < j ∧ j < Fin.last (n + 1)} •
          f (I.erase i) (by grind : IsCone _ (m - 1))

/-- The element at `I`, or zero if `I` does not have degree `m`. -/
noncomputable def coeff (I : Finset (Fin (n + 2))) (m : ℤ) : M.X m :=
  if h : IsCone I m then f I h else 0

/-- The coefficient at a subset of degree `m`. -/
theorem coeff_of {I : Finset (Fin (n + 2))} {m : ℤ} (h : IsCone I m) : f.coeff I m = f I h :=
  dite_eq_left h

/-- The other coefficients are zero. -/
theorem coeff_eq_zero {I : Finset (Fin (n + 2))} {m : ℤ} (h : ¬ IsCone I m) : f.coeff I m = 0 :=
  dite_eq_right h

/-- The condition of coherence in terms of coefficients. -/
theorem isCoherent_iff : f.IsCoherent ↔ ∀ (I : Finset (Fin (n + 2))) (p q : ℤ), q = p - 1 →
    IsCone I p → -M.d p q (f.coeff I p) =
      ∑ i ∈ I with i < Fin.last (n + 1), (-1 : ℤ) ^ countAfter I i • f.coeff (I.erase i) q := by
  have key : ∀ (I : Finset (Fin (n + 2))) (m : ℤ) (h : IsCone I m),
      (-M.d m (m - 1) (f I h) = if h₀ : m = 0 then 0
        else ∑ i : {i // i ∈ I ∧ i < Fin.last (n + 1)},
          (-1 : ℤ) ^ #{j ∈ I | i.1 < j ∧ j < Fin.last (n + 1)} •
            f (I.erase i) (by grind : IsCone _ (m - 1))) ↔
      -M.d m (m - 1) (f.coeff I m) = ∑ i ∈ I with i < Fin.last (n + 1),
        (-1 : ℤ) ^ countAfter I i • f.coeff (I.erase i) (m - 1) := by
    intro I m h
    rw [f.coeff_of h]
    apply Eq.congr rfl
    split_ifs with h0
    · refine (sum_eq_zero fun i _ => ?_).symm
      rw [f.coeff_eq_zero (by grind), smul_zero]
    · rw [← Finset.sum_coe_sort {i ∈ I | i < Fin.last (n + 1)}]
      refine (Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun i => ?_).symm
      rw [f.coeff_of (by grind)]
      rfl
  constructor
  · rintro h I p _ rfl hI; exact (key I p hI).1 (h I p hI)
  · intro h I m hI; exact (key I m hI).2 (h I m _ rfl hI)

open Classical in
/-- The family on `Δ[n]` whose value at an injective map `α` is, up to sign, the element at
`cone α`, and whose other values are zero. -/
noncomputable def toSimplexFamily : SimplexFamily M n := fun m α =>
  if h : Function.Injective α.toOrderHom then coneSign m • f (cone α.toOrderHom) (isCone_cone h)
  else 0

/-- The value at an injective map. -/
theorem toSimplexFamily_of_injective {m : ℕ} {α : ⦋m⦌ ⟶ ⦋n⦌}
    (h : Function.Injective α.toOrderHom) :
    f.toSimplexFamily m α = coneSign m • f.coeff (cone α.toOrderHom) m :=
  (dite_eq_left h).trans (by rw [f.coeff_of (isCone_cone h)])

/-- The value at a map that is not injective. -/
theorem toSimplexFamily_eq_zero {m : ℕ} {α : ⦋m⦌ ⟶ ⦋n⦌}
    (h : ¬ Function.Injective α.toOrderHom) : f.toSimplexFamily m α = 0 :=
  dite_eq_right h

private theorem d_succ_iff {m : ℕ} {α : ⦋m + 1⦌ ⟶ ⦋n⦌} (h : Function.Injective α.toOrderHom) :
    (-M.d (m + 1 : ℕ) m (f.coeff (cone α.toOrderHom) (m + 1 : ℕ)) =
      ∑ i ∈ cone α.toOrderHom with i < Fin.last (n + 1),
        (-1 : ℤ) ^ countAfter (cone α.toOrderHom) i • f.coeff ((cone α.toOrderHom).erase i) m) ↔
    M.d (m + 1 : ℕ) m (f.toSimplexFamily (m + 1) α) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • f.toSimplexFamily m (SimplexCategory.δ i ≫ α) := by
  have e (i : Fin (m + 2)) :
      (-1 : ℤ) ^ (i : ℕ) • f.toSimplexFamily m (SimplexCategory.δ i ≫ α) =
        -(coneSign (m + 1) • (-1 : ℤ) ^ (m + 1 - i : ℕ) •
          f.coeff (cone (α.toOrderHom ∘ i.succAbove)) (m : ℤ)) := by
    rw [f.toSimplexFamily_of_injective (α := SimplexCategory.δ i ≫ α)
      (h.comp (Fin.succAbove_right_injective (p := i))), smul_smul,
      smul_smul, ← coneSign_succ m i (by lia), mul_neg, neg_smul]
    rfl
  rw [sum_cone (fun I => f.coeff I (m : ℤ)) h, sum_congr rfl fun i _ => e i, sum_neg_distrib,
    ← smul_sum, f.toSimplexFamily_of_injective h, map_zsmul]
  constructor
  · intro h; rw [← h]; simp
  · intro h
    have := congrArg (coneSign (m + 1) • ·) h
    simp only [smul_neg, smul_smul, coneSign_mul_self, one_smul] at this
    rw [this, neg_neg]

/-- A cone family is coherent exactly when the family on `Δ[n]` is normalized. -/
theorem isNormalized_toSimplexFamily_iff : f.toSimplexFamily.IsNormalized ↔ f.IsCoherent := by
  have h0 (I : Finset (Fin (n + 2))) : ∑ i ∈ I with i < Fin.last (n + 1),
      (-1 : ℤ) ^ countAfter I i • f.coeff (I.erase i) (-1) = 0 :=
    sum_eq_zero fun i _ => by rw [f.coeff_eq_zero fun hh => absurd hh.1 (by lia), smul_zero]
  have hinj (α : ⦋0⦌ ⟶ ⦋n⦌) : Function.Injective α.toOrderHom :=
    fun a b _ => Subsingleton.elim (α := Fin 1) a b
  rw [isCoherent_iff]
  constructor
  · intro h I p q hq hI
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hI.1
    obtain ⟨α, hα, rfl⟩ := hI.exists_cone_eq
    cases m with
    | zero =>
      obtain rfl : q = -1 := by simpa using hq
      have := h.d_zero (SimplexCategory.mkHom α)
      rw [f.toSimplexFamily_of_injective (α := SimplexCategory.mkHom α) hα, coneSign, zero_mul,
        Nat.zero_div, pow_zero, one_smul] at this
      exact (h0 _).symm ▸ neg_eq_zero.2 this
    | succ m =>
      obtain rfl : q = m := by push_cast at hq; lia
      exact (f.d_succ_iff (α := SimplexCategory.mkHom α) hα).2 (h.d_succ _)
  · intro h
    refine SimplexFamily.IsNormalized.of_injective _ (fun α => f.toSimplexFamily_eq_zero)
      (fun α hα => (f.d_succ_iff hα).1 (h _ _ _ (by push_cast; ring) (isCone_cone hα)))
      fun α => ?_
    have := h _ (0 : ℕ) (-1) (by simp) (isCone_cone (hinj α))
    rw [h0, neg_eq_zero] at this
    rw [f.toSimplexFamily_of_injective (hinj α), map_zsmul, this, smul_zero]

/-- A cone family is determined by its family on `Δ[n]`. -/
theorem toSimplexFamily_injective :
    Function.Injective (toSimplexFamily : ConeFamily M n → SimplexFamily M n) := by
  intro f g h
  funext I m hI
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hI.1
  obtain ⟨α, hα, rfl⟩ := hI.exists_cone_eq
  have := congrArg (coneSign m • ·) (congrFun₂ h m (SimplexCategory.mkHom α))
  rw [f.toSimplexFamily_of_injective (α := SimplexCategory.mkHom α) hα,
    g.toSimplexFamily_of_injective (α := SimplexCategory.mkHom α) hα, smul_smul, smul_smul,
    coneSign_mul_self, one_smul, one_smul] at this
  exact (f.coeff_of hI).symm.trans (this.trans (g.coeff_of hI))

/-- Every family that vanishes on degenerate simplices comes from a cone family. -/
theorem exists_toSimplexFamily_eq (c : SimplexFamily M n)
    (h : ∀ {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌), ¬ Function.Injective α.toOrderHom → c m α = 0) :
    ∃ f : ConeFamily M n, f.toSimplexFamily = c := by
  have hex : ∀ (I : Finset (Fin (n + 2))) (m : ℤ), IsCone I m → ∃ z : M.X m,
      ∀ (q : ℕ) (α : ⦋q⦌ ⟶ ⦋n⦌), (q : ℤ) = m → Function.Injective α.toOrderHom →
        cone α.toOrderHom = I → HEq z (coneSign q • c q α) := by
    intro I m hI
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hI.1
    obtain ⟨α, hα, rfl⟩ := hI.exists_cone_eq
    refine ⟨coneSign q • c q (SimplexCategory.mkHom α), fun q' α' e h1 h2 => ?_⟩
    obtain rfl : q' = q := by exact_mod_cast e
    obtain rfl : α' = SimplexCategory.mkHom α :=
      SimplexCategory.Hom.ext _ _ (cone_injective h1 hα h2)
    rfl
  choose f hf using hex
  let g : ConeFamily M n := fun I m h => f I m h
  refine ⟨g, funext₂ fun m α => ?_⟩
  by_cases hα : Function.Injective α.toOrderHom
  · have e : g.coeff (cone α.toOrderHom) m = coneSign m • c m α :=
      (g.coeff_of (isCone_cone hα)).trans
        (eq_of_heq (hf _ _ (isCone_cone hα) m α rfl hα rfl))
    rw [toSimplexFamily_of_injective _ hα, e, smul_smul, coneSign_mul_self, one_smul]
  · rw [toSimplexFamily_eq_zero _ hα, h _ hα]

/-- Coherent cone families are the same as normalized families on `Δ[n]`. -/
noncomputable def equiv (M : ChainComplex (ModuleCat.{v} k) ℤ) (n : ℕ) :
    {f : ConeFamily M n // f.IsCoherent} ≃ {c : SimplexFamily M n // c.IsNormalized} :=
  Equiv.ofBijective (fun f => ⟨_, f.1.isNormalized_toSimplexFamily_iff.2 f.2⟩)
    ⟨fun _ _ h => Subtype.ext (toSimplexFamily_injective (congrArg Subtype.val h)), fun c => by
      obtain ⟨f, hf⟩ := exists_toSimplexFamily_eq c.1 c.2.eq_zero
      exact ⟨⟨f, f.isNormalized_toSimplexFamily_iff.1 (hf ▸ c.2)⟩, Subtype.ext hf⟩⟩

/-- The bijection sends `f` to `f.toSimplexFamily`. -/
@[simp]
theorem equiv_apply (f : {f : ConeFamily M n // f.IsCoherent}) :
    (equiv M n f).1 = f.1.toSimplexFamily :=
  rfl

end ConeFamily

end HigherAlgebra.DoldKan
