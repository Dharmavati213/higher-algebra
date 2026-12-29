module

public import HigherAlgebra.Homology.MultiAdditiveTotalLift
import Mathlib.Tactic.Ring

/-!
# The total complex and the order of the variables

The differential of the total complex of a multi-additive functor depends on the order of the
variables. Let `σ : J' ≃ J` be a bijection of finite linear orders, and let `G` be a functor of
variables `A (σ i)` in the order of `J'`. Let `T'` be an extension of `G` to nonnegatively graded
chain complexes. We show that `T'` is also an extension of the same functor with its variables in
the order of `J`.

The summands have to be identified with the Koszul sign. Its exponent is the sum of the products
`p (σ i) * p (σ j)` over all pairs of variables whose order is reversed. Lowering the degree of one
variable by one changes this exponent by the sum of the degrees of the variables that it passes.
This accounts for the difference of the signs in the two differentials.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u' w w'

namespace HigherAlgebra.MultiAdditive

variable {J : Type w} [LinearOrder J] {J' : Type w'} [Fintype J'] [LinearOrder J']
  (σ : J' ≃ J)

/-- The Koszul sign of a change of the order of the variables, for variables of degrees `p`. -/
@[expose] def koszulSign (p : J → ℕ) : ℤ :=
  (-1) ^ ∑ x : J' × J' with x.1 < x.2 ∧ σ x.2 < σ x.1, p (σ x.1) * p (σ x.2)

/-- The square of the Koszul sign is one. -/
theorem koszulSign_mul_self (p : J → ℕ) : koszulSign σ p * koszulSign σ p = 1 := by
  rw [koszulSign, ← pow_add, ← two_mul, pow_mul]
  simp

/-- Multiplying twice by the Koszul sign does nothing. -/
theorem koszulSign_smul_smul {M : Type*} [AddCommGroup M] (p : J → ℕ) (x : M) :
    koszulSign σ p • koszulSign σ p • x = x := by
  rw [smul_smul, koszulSign_mul_self, one_smul]

/-- The sum of the degrees of the variables that `j` passes. -/
private def passed (r : J' → ℕ) (j : J') : ℕ :=
  ∑ l, ((if j < l ∧ σ l < σ j then r l else 0) + if l < j ∧ σ j < σ l then r l else 0)

private lemma sum_mul_of_add_one (r r' : J' → ℕ) (j : J') (h : r j = r' j + 1)
    (h' : ∀ l ≠ j, r l = r' l) :
    ∑ x : J' × J' with x.1 < x.2 ∧ σ x.2 < σ x.1, r x.1 * r x.2 =
      ∑ x : J' × J' with x.1 < x.2 ∧ σ x.2 < σ x.1, r' x.1 * r' x.2 + passed σ r j := by
  have h₁ (x : J' × J') : (if x.1 < x.2 ∧ σ x.2 < σ x.1 then r x.1 * r x.2 else 0) =
      (if x.1 < x.2 ∧ σ x.2 < σ x.1 then r' x.1 * r' x.2 else 0) +
      ((if x.1 = j then (if j < x.2 ∧ σ x.2 < σ j then r x.2 else 0) else 0) +
      (if x.2 = j then (if x.1 < j ∧ σ j < σ x.1 then r x.1 else 0) else 0)) := by
    obtain ⟨a, b⟩ := x
    dsimp only
    by_cases ha : a = j
    · subst ha
      by_cases hb : b = a
      · subst hb; simp
      · rw [h, h' b hb]
        simp only [ite_eq_right hb]
        split_ifs <;> ring
    · by_cases hb : b = j
      · subst hb
        rw [h, h' a ha]
        simp only [ite_eq_right ha]
        split_ifs <;> ring
      · simp [ha, hb, h' a ha, h' b hb]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_congr rfl fun x _ => h₁ x,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_prod_type (f := fun x =>
      if x.1 = j then (if j < x.2 ∧ σ x.2 < σ j then r x.2 else 0) else 0),
    Fintype.sum_prod_type_right (f := fun x : J' × J' =>
      if x.2 = j then (if x.1 < j ∧ σ j < σ x.1 then r x.1 else 0) else 0), passed,
    Finset.sum_add_distrib]
  congr 2
  · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]; simp
  · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]; simp

private lemma sum_add_passed (r : J' → ℕ) (j : J') :
    ∑ l with σ l < σ j, r l + passed σ r j + ∑ l with l < j, r l =
      2 * ∑ l with l < j ∨ σ l < σ j, r l := by
  rw [passed, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases lt_trichotomy l j with h | rfl | h
  · rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with h' | h'
    · simp [h, h', h.not_gt, h'.not_gt]; ring
    · simp [h, h', h.not_gt, h'.not_gt]; ring
  · simp
  · rcases lt_or_gt_of_ne (σ.injective.ne h.ne') with h' | h'
    · simp [h, h', h.not_gt, h'.not_gt]; ring
    · simp [h, h', h.not_gt, h'.not_gt]

variable [Fintype J]

/-- The signs in the differentials for the two orders differ by the change of the Koszul sign. -/
private lemma pow_mul_koszulSign_lowerDegree (p : J → ℕ) (j : J')
    (h : p (σ j) - 1 + 1 = p (σ j)) :
    (-1 : ℤ) ^ (∑ k with k < σ j, p k) * koszulSign σ (lowerDegree p (σ j)) =
      koszulSign σ p * (-1) ^ ∑ l with l < j, p (σ l) := by
  have h₁ := sum_mul_of_add_one σ (fun i => p (σ i)) (fun i => lowerDegree p (σ j) (σ i)) j
    (by simp [h]) fun l hl => (Function.update_of_ne (fun h => hl (σ.injective h)) _ _).symm
  have h₂ := sum_add_passed σ (fun i => p (σ i)) j
  have h₃ : ∑ k with k < σ j, p k = ∑ l with σ l < σ j, p (σ l) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact (Equiv.sum_comp σ fun k => if k < σ j then p k else 0).symm
  rw [koszulSign, koszulSign, ← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (_ + _), h₃]
  congr 1
  omega

variable {A : J → Type u} [∀ j, Category.{v} (A j)] [∀ j, Preadditive (A j)]
  {B : Type u'} [Category.{v'} B] [Preadditive B] {G : (∀ i, A (σ i)) ⥤ B}
  {T' : (∀ i, ChainComplex (A (σ i)) ℕ) ⥤ ChainComplex B ℕ}

namespace TotalComplexData

/-- An extension of a functor to chain complexes is also an extension of the functor with its
variables in another order. The inclusion of a summand is multiplied by the Koszul sign. -/
def reindex (t : NatTotalComplexData G T') :
    NatTotalComplexData (Pi.comap A σ ⋙ G) (Pi.comap (fun j => ChainComplex (A j) ℕ) σ ⋙ T') where
  ι K m p hp := koszulSign σ p •
    t.ι (fun i => K (σ i)) m (fun i => p (σ i)) ((Equiv.sum_comp σ p).trans hp)
  isColimit K m := by
    let E : {p : J → ℕ // ∑ i, p i = m} ≃ {p : J' → ℕ // ∑ i, p i = m} :=
      { toFun p := ⟨fun i => p.1 (σ i), (Equiv.sum_comp σ p.1).trans p.2⟩
        invFun p := ⟨fun i => p.1 (σ.symm i), (Equiv.sum_comp σ.symm p.1).trans p.2⟩
        left_inv p := by simp
        right_inv p := by simp }
    let h := (t.isColimit (fun i => K (σ i)) m).whiskerEquivalence (Discrete.equivalence E)
    refine Cofan.IsColimit.mk _ (fun s => h.desc
      ⟨s.pt, Discrete.natTrans fun p => koszulSign σ p.as.1 • s.inj p.as⟩) (fun s p => ?_)
      fun s f hf => h.hom_ext fun ⟨p⟩ => ?_
    · have := h.fac ⟨s.pt, Discrete.natTrans fun p => koszulSign σ p.as.1 • s.inj p.as⟩ ⟨p⟩
      refine (Preadditive.zsmul_comp _ _ _).trans
        ((congrArg (fun t => koszulSign σ p.1 • t) this).trans ?_)
      exact koszulSign_smul_smul σ p.1 _
    · refine Eq.trans ?_ (h.fac
        ⟨s.pt, Discrete.natTrans fun p => koszulSign σ p.as.1 • s.inj p.as⟩ ⟨p⟩).symm
      have hf : koszulSign σ p.1 • (t.ι (fun i => K (σ i)) m _ (E p).2 ≫ f) = s.inj p :=
        (Preadditive.zsmul_comp _ _ _).symm.trans (hf p)
      exact (koszulSign_smul_smul σ p.1 _).symm.trans (congrArg (fun t => koszulSign σ p.1 • t) hf)
  ι_d K m p hp := by
    refine (Preadditive.zsmul_comp _ _ _).trans ((congrArg (koszulSign σ p • ·)
      (t.ι_d (fun i => K (σ i)) m _ _)).trans (Finset.smul_sum.trans ?_))
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Equiv.sum_comp σ _)
    have e : (fun i => lowerDegree p (σ j) (σ i)) = lowerDegree (fun i => p (σ i)) j := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · rw [lowerDegree, lowerDegree, Function.update_of_ne hi,
          Function.update_of_ne fun h => hi (σ.injective h)]
    have hs : ∑ i, lowerDegree (fun i => p (σ i)) j i = ∑ i, lowerDegree p (σ j) i := by
      rw [← e]
      exact Equiv.sum_comp σ _
    by_cases h₁ : ∑ i, lowerDegree p (σ j) i = m
    · have h₂ := (sum_lowerDegree_eq_iff hp (σ j)).1 h₁
      rw [dite_eq_left h₁, dite_eq_left (hs.trans h₁)]
      refine Eq.trans ?_ (congrArg _ (Preadditive.comp_zsmul _ _ _)).symm
      refine (smul_smul _ _ _).trans (Eq.trans ?_ (smul_smul _ _ _).symm)
      refine congrArg₂ (· • ·) (pow_mul_koszulSign_lowerDegree σ p j h₂).symm ?_
      have h₃ := t.map_comp_ι_congr (fun i => K (σ i)) e rfl ((Equiv.sum_comp σ _).trans h₁)
        (hs.trans h₁) (fun i => partialDifferential K p (σ j) (σ i))
        (partialDifferential (fun i => K (σ i)) (fun i => p (σ i)) j) fun k => by
          by_cases hk : k = j
          · subst hk
            simp [partialDifferential]
          · have hk' : σ k ≠ σ j := fun h => hk (σ.injective h)
            simp [partialDifferential, hk, hk']
      rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id] at h₃
      exact h₃.symm
    · rw [dite_eq_right h₁, dite_eq_right fun h => h₁ (hs.symm.trans h)]
      exact smul_zero _
  ι_map K L f m p hp := by
    refine (Preadditive.zsmul_comp _ _ _).trans
      (Eq.trans (congrArg _ ?_) (Preadditive.comp_zsmul _ _ _).symm)
    exact t.ι_map (fun i => K (σ i)) (fun i => L (σ i)) (fun i => f (σ i)) m _ _

/-- The inclusions of the summands for the new order of the variables. -/
theorem reindex_ι (t : NatTotalComplexData G T') (K : ∀ j, ChainComplex (A j) ℕ) (m : ℕ)
    (p : J → ℕ) (hp : ∑ j, p j = m) :
    (t.reindex σ).ι K m p hp = koszulSign σ p •
      t.ι (fun i => K (σ i)) m (fun i => p (σ i)) ((Equiv.sum_comp σ p).trans hp) := by
  rfl

/-- The projections to the summands for the new order of the variables. -/
theorem reindex_π (t : NatTotalComplexData G T') (K : ∀ j, ChainComplex (A j) ℕ) (m : ℕ)
    (p : J → ℕ) (hp : ∑ j, p j = m) :
    (t.reindex σ).π K m p hp = koszulSign σ p •
      t.π (fun i => K (σ i)) m (fun i => p (σ i)) ((Equiv.sum_comp σ p).trans hp) := by
  refine (t.reindex σ).hom_ext fun q hq => ?_
  by_cases h : q = p
  · subst h
    refine (ι_π _ K m q hq).trans (Eq.symm ?_)
    refine (Preadditive.comp_zsmul _ _ _).trans ((congrArg (koszulSign σ q • ·)
      (Preadditive.zsmul_comp _ _ _)).trans ((koszulSign_smul_smul σ q _).trans ?_))
    exact t.ι_π _ _ _ _
  · refine (ι_π_of_ne _ K m hp hq h).trans (Eq.symm ?_)
    refine (Preadditive.comp_zsmul _ _ _).trans ((congrArg (koszulSign σ p • ·)
      ((Preadditive.zsmul_comp _ _ _).trans ((congrArg (koszulSign σ q • ·)
        (t.ι_π_of_ne _ m _ _ fun h' => h ?_)).trans (smul_zero _)))).trans (smul_zero _))
    funext j
    simpa using congrFun h' (σ.symm j)

end TotalComplexData

end HigherAlgebra.MultiAdditive
