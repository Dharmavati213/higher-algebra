module

public import HigherAlgebra.DGCategory.Pairing
public import HigherAlgebra.DoldKan.SimplexFamily

/-!
# The Alexander–Whitney product of families of chains

Let `M`, `N`, `P` be chain complexes of modules indexed by the integers, with a pairing `b` of `M`
and `N` with values in `P`. Let `x` and `y` be families of `M` and `N` on the standard simplex
`Δ[n]`. Their product `prod b x y` is the family of `P` whose value at `α : ⦋m⦌ ⟶ ⦋n⦌` is the sum
over `0 ≤ p ≤ m` of the products of the value of `x` at the front face of `α` on `0, …, p` and the
value of `y` at the back face of `α` on `p, …, m`.

If the pairing satisfies the Leibniz rule and both families are normalized, then the product is
normalized. The product is compatible with the restriction along monotone maps and with chain maps.
It is associative and unital if the pairings are. The unit is the family `unit n e` of a cycle `e`
of degree `0`, with value `e` in degree `0` and zero in positive degrees.

For the composition of maps between chain complexes in a preadditive category this product is also
`mappingSimplicialSetComp` in `HigherToposTheory.Chapter4.ChainComplexMappingComposition`. Here the
pairing is arbitrary.
-/

@[expose] public section

open CategoryTheory HigherToposTheory.ChainComplexMappingComposition
open scoped Simplicial

universe v u

namespace HigherAlgebra

variable {k : Type u} [CommRing k]

/-- A pairing of chain complexes followed by a chain map. -/
def ComplexPairing.compHom {M N P Q : ChainComplex (ModuleCat.{v} k) ℤ}
    (b : ComplexPairing M N P) (φ : P ⟶ Q) : ComplexPairing M N Q :=
  fun _ _ n h => (b h).compr₂ (φ.f n).hom

namespace DoldKan.SimplexFamily

variable {M N P Q R S M' N' P' : ChainComplex (ModuleCat.{v} k) ℤ} {n : ℕ}

section Map

/-- The image of a family under a chain map. -/
def map (φ : M ⟶ N) (c : SimplexFamily M n) : SimplexFamily N n :=
  fun m α => φ.f m (c m α)

/-- The image of a normalized family is normalized. -/
theorem IsNormalized.map (φ : M ⟶ N) {c : SimplexFamily M n} (hc : c.IsNormalized) :
    (c.map φ).IsNormalized where
  eq_zero α h := (congrArg (φ.f _) (hc.eq_zero α h)).trans (map_zero _)
  d_succ α := by
    refine (ComplexPairing.d_hom_apply φ _ _ _).trans ((congrArg (φ.f _) (hc.d_succ α)).trans ?_)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _
  d_zero α := (ComplexPairing.d_hom_apply φ _ _ _).trans
    ((congrArg (φ.f _) (hc.d_zero α)).trans (map_zero _))

end Map

section Unit

/-- The family with value `e` in degree `0` and value zero in positive degrees. -/
def unit (n : ℕ) (e : M.X 0) : SimplexFamily M n
  | 0, _ => e
  | _ + 1, _ => 0

/-- The family of a cycle is normalized. -/
theorem isNormalized_unit {e : M.X 0} (he : M.d 0 (-1) e = 0) : (unit n e).IsNormalized where
  eq_zero {m} α h := by
    cases m with
    | zero => exact (h fun a b _ => Subsingleton.elim (α := Fin 1) a b).elim
    | succ m => rfl
  d_succ {m} α := by
    refine (map_zero _).trans ?_
    cases m with
    | zero => rw [Fin.sum_univ_two]; simp [unit]
    | succ m => simp [unit]
  d_zero _ := he

/-- The restriction of the family of `e` is the family of `e`. -/
theorem unit_pullback (e : M.X 0) {l : ℕ} (β : ⦋l⦌ ⟶ ⦋n⦌) : (unit n e).pullback β = unit l e := by
  funext m α
  cases m <;> rfl

/-- The image of the family of `e` under a chain map `φ` is the family of `φ e`. -/
theorem map_unit (φ : M ⟶ N) (e : M.X 0) : (unit n e).map φ = unit n (φ.f 0 e) := by
  funext m α
  cases m with
  | zero => rfl
  | succ m => exact map_zero _

private theorem unit_of_ne (e : M.X 0) {m : ℕ} (hm : m ≠ 0) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    unit n e m α = 0 := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ m => rfl

end Unit

/-- The Alexander–Whitney product of two families. -/
def prod (b : ComplexPairing M N P) (x : SimplexFamily M n) (y : SimplexFamily N n) :
    SimplexFamily P n := fun m α =>
  ∑ p : Fin (m + 1), b (by lia : ((p : ℕ) : ℤ) + (m - p : ℕ) = m) (x p (front p ≫ α))
    (y (m - p) (back p ≫ α))

section Congr

private theorem heq_of_val {x : SimplexFamily M n} {a a' : ℕ} (h : a = a') {u : ⦋a⦌ ⟶ ⦋n⦌}
    {u' : ⦋a'⦌ ⟶ ⦋n⦌} (hu : ∀ (j : ℕ) (h1 : j < a + 1) (h2 : j < a' + 1),
      u.toOrderHom ⟨j, h1⟩ = u'.toOrderHom ⟨j, h2⟩) : HEq (x a u) (x a' u') := by
  subst h
  obtain rfl : u = u' := by ext j : 3; exact hu j j.2 j.2
  rfl

private theorem pairing_congr (b : ComplexPairing M N P) {p p' q q' m : ℤ} (hp : p = p')
    (hq : q = q') (h : p + q = m) (h' : p' + q' = m) {x : M.X p} {x' : M.X p'} {y : N.X q}
    {y' : N.X q'} (hx : HEq x x') (hy : HEq y y') : b h x y = b h' x' y' := by
  subst hp hq
  rw [eq_of_heq hx, eq_of_heq hy]

private theorem apply_congr {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) {i j : Fin (m + 1)} (h : (i : ℕ) = j) :
    α.toOrderHom i = α.toOrderHom j := by
  rw [Fin.ext h]

end Congr

section Leibniz

private theorem IsNormalized.d_eq_zero {c : SimplexFamily M n} (hc : c.IsNormalized) {a : ℕ}
    (ha : a = 0) {q : ℤ} (hq : q = -1) (α : ⦋a⦌ ⟶ ⦋n⦌) : M.d a q (c a α) = 0 := by
  subst ha hq; exact hc.d_zero α

private theorem IsNormalized.heq_d {c : SimplexFamily M n} (hc : c.IsNormalized) {a m : ℕ}
    (e : a = m + 1) {q : ℤ} (hq : q = m) {α : ⦋a⦌ ⟶ ⦋n⦌} {β : ⦋m + 1⦌ ⟶ ⦋n⦌}
    (hβ : ∀ (j : ℕ) (h1 : j < a + 1) (h2 : j < m + 1 + 1),
      α.toOrderHom ⟨j, h1⟩ = β.toOrderHom ⟨j, h2⟩) :
    HEq (M.d a q (c a α))
      (∑ t : Fin (m + 2), (-1 : ℤ) ^ (t : ℕ) • c m (SimplexCategory.δ t ≫ β)) := by
  subst e hq
  obtain rfl : α = β := by ext j : 3; exact hβ j j.2 j.2
  rw [hc.d_succ]

/-- The products of the values of two families, in total degree `s`. -/
private def pairing (b : ComplexPairing M N P) (x : SimplexFamily M n) (y : SimplexFamily N n)
    (s : ℕ) : Pairing n (P.X (s : ℤ)) := fun {a c} u w =>
  if h : a + c = s then b (by lia : (a : ℤ) + c = s) (x a u) (y c w) else 0

variable {b : ComplexPairing M N P} {x : SimplexFamily M n} {y : SimplexFamily N n}

private theorem pairing_of {s a c : ℕ} (h : a + c = s) (u : ⦋a⦌ ⟶ ⦋n⦌) (w : ⦋c⦌ ⟶ ⦋n⦌) :
    pairing b x y s u w = b (by lia : (a : ℤ) + c = s) (x a u) (y c w) :=
  dite_eq_left h

private theorem prod_eq_aw (m : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    prod b x y m α = aw α (pairing b x y m) :=
  Finset.sum_congr rfl fun p _ => (pairing_of (by lia) _ _).symm

private theorem eq_frontBoundary (hx : x.IsNormalized) {m : ℕ} (α : ⦋m + 1⦌ ⟶ ⦋n⦌)
    (i : Fin (m + 2)) (h1 : ((i : ℕ) : ℤ) - 1 + (m + 1 - i : ℕ) = m) :
    b h1 (M.d i (((i : ℕ) : ℤ) - 1) (x i (front i ≫ α))) (y (m + 1 - i) (back i ≫ α)) =
      frontBoundary α (pairing b x y m) i := by
  obtain rfl | ⟨p, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · exact (DFunLike.congr_fun ((congrArg (b h1) (hx.d_eq_zero (a := 0) rfl rfl _)).trans
      (map_zero _)) _).trans rfl
  · rw [frontBoundary, Fin.cases_succ]
    have e : ((p.succ : ℕ) : ℤ) - 1 = (p : ℕ) := by simp
    refine (pairing_congr b e (show ((m + 1 - (p.succ : ℕ) : ℕ) : ℤ) = (m - p : ℕ) by simp) h1
      (by lia) (hx.heq_d (m := p) (by simp) e (β := seg 0 (p + 1) (by lia) ≫ α) ?_)
      (heq_of_val (a' := m - p) (by simp) (u' := seg (p + 1) (m - p) (by lia) ≫ α) ?_)).trans ?_
    · exact fun j h2 h3 => apply_congr α (by simp [front])
    · exact fun j h2 h3 => apply_congr α (by simp [back])
    · rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [firstTerm, pairing_of (by lia), map_zsmul]
      rfl

private theorem eq_backBoundary (hy : y.IsNormalized) {m : ℕ} (α : ⦋m + 1⦌ ⟶ ⦋n⦌)
    (i : Fin (m + 2)) (h1 : ((i : ℕ) : ℤ) + (((m + 1 - i : ℕ) : ℤ) - 1) = m) :
    ((i : ℕ) : ℤ).negOnePow • b h1 (x i (front i ≫ α))
      (N.d (m + 1 - i : ℕ) (((m + 1 - i : ℕ) : ℤ) - 1) (y (m + 1 - i) (back i ≫ α))) =
      backBoundary α (pairing b x y m) i := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨p, rfl⟩ | rfl
  · rw [backBoundary, Fin.lastCases_castSucc]
    have hp : m + 1 - (p.castSucc : ℕ) = m - p + 1 := by
      have := p.2; simp only [Fin.val_castSucc]; lia
    have e : ((m + 1 - (p.castSucc : ℕ) : ℕ) : ℤ) - 1 = (m - p : ℕ) := by rw [hp]; simp
    have hd := hy.heq_d hp e (α := back p.castSucc ≫ α) (β := seg p (m - p + 1) (by lia) ≫ α)
      fun j h2 h3 => apply_congr α (by simp [back])
    refine (congrArg _ (pairing_congr b rfl e h1 (by lia) HEq.rfl hd)).trans ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [secondTerm, pairing_of (by lia), map_zsmul, pow_add, mul_smul]
    rfl
  · rw [hy.d_eq_zero (by simp) (by simp), map_zero, smul_zero, backBoundary, Fin.lastCases_last]

/-- If the pairing satisfies the Leibniz rule, then the product of normalized families is
normalized. -/
theorem IsNormalized.prod (hb : b.IsLeibniz) (hx : x.IsNormalized) (hy : y.IsNormalized) :
    (prod b x y).IsNormalized where
  eq_zero {m} α h := by
    cases m with
    | zero => exact (h fun a b _ => Subsingleton.elim (α := Fin 1) a b).elim
    | succ m =>
      obtain ⟨i, α, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective α h
      rw [prod_eq_aw]
      refine aw_zero_of_repeat _ i ?_ _ fun {a c} u w h => ?_
      · change α.toOrderHom (i.predAbove i.castSucc) = α.toOrderHom (i.predAbove i.succ)
        simp
      · unfold pairing
        split_ifs with hs
        · rcases h with h | h
          · rw [hx.eq_zero _ h, map_zero, LinearMap.zero_apply]
          · rw [hy.eq_zero _ h, map_zero]
        · rfl
  d_succ {m} α := by
    simp only [prod_eq_aw]
    refine boundary_chain_map α (pairing b x y (m + 1)) (pairing b x y m)
      (P.d (m + 1 : ℕ) m).hom.toAddMonoidHom fun i => ?_
    rw [pairing_of (by lia : (i : ℕ) + (m + 1 - i) = m + 1)]
    refine (hb.d_apply _ (by lia : ((i : ℕ) : ℤ) - 1 + (m + 1 - i : ℕ) = m)
      (by lia : ((i : ℕ) : ℤ) + (((m + 1 - i : ℕ) : ℤ) - 1) = m) _ _).trans ?_
    rw [eq_frontBoundary hx, eq_backBoundary hy]
  d_zero α := by
    change P.d (0 : ℕ) (-1) (∑ p : Fin 1, _) = 0
    refine (map_sum (P.d (0 : ℕ) (-1)).hom _ _).trans (Finset.sum_eq_zero fun p _ => ?_)
    change P.d (0 : ℕ) (-1) _ = 0
    rw [hb.d_apply _ (by lia : ((p : ℕ) : ℤ) - 1 + (0 - p : ℕ) = -1)
      (by lia : ((p : ℕ) : ℤ) + (((0 - p : ℕ) : ℤ) - 1) = -1), hx.d_eq_zero (by lia) (by lia),
      hy.d_eq_zero (by lia) (by lia), map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

end Leibniz

section Naturality

/-- The product is compatible with the restriction along monotone maps. -/
theorem prod_pullback (b : ComplexPairing M N P) (x : SimplexFamily M n) (y : SimplexFamily N n)
    {l : ℕ} (β : ⦋l⦌ ⟶ ⦋n⦌) :
    (prod b x y).pullback β = prod b (x.pullback β) (y.pullback β) := by
  funext m α
  simp only [prod, pullback, Category.assoc]

/-- The image of a product under a chain map is a product for the composite pairing. -/
theorem map_prod (b : ComplexPairing M N P) (φ : P ⟶ Q) (x : SimplexFamily M n)
    (y : SimplexFamily N n) : (prod b x y).map φ = prod (b.compHom φ) x y := by
  funext m α
  exact map_sum _ _ _

/-- Chain maps that are compatible with two pairings are compatible with the products. -/
theorem map_prod_eq {b : ComplexPairing M N P} {b' : ComplexPairing M' N' P'} {f : M ⟶ M'}
    {g : N ⟶ N'} {φ : P ⟶ P'} (h : ∀ ⦃p q m : ℤ⦄ (h : p + q = m) (x : M.X p) (y : N.X q),
      φ.f m (b h x y) = b' h (f.f p x) (g.f q y)) (x : SimplexFamily M n) (y : SimplexFamily N n) :
    (prod b x y).map φ = prod b' (x.map f) (y.map g) := by
  rw [map_prod]
  funext m α
  exact Finset.sum_congr rfl fun p _ => h _ _ _

end Naturality

section Algebra

/-- The product is associative if the pairings are associative. -/
theorem prod_assoc {b₁ : ComplexPairing M N P} {b₂ : ComplexPairing P Q S}
    {b₃ : ComplexPairing N Q R} {b₄ : ComplexPairing M R S}
    (h : ∀ ⦃p q r a c m : ℤ⦄ (h1 : p + q = a) (h2 : q + r = c) (h3 : a + r = m) (h4 : p + c = m)
      (x : M.X p) (y : N.X q) (z : Q.X r), b₂ h3 (b₁ h1 x y) z = b₄ h4 x (b₃ h2 y z))
    (x : SimplexFamily M n) (y : SimplexFamily N n) (z : SimplexFamily Q n) :
    prod b₂ (prod b₁ x y) z = prod b₄ x (prod b₃ y z) := by
  funext m α
  let F : CutPair m → S.X (m : ℤ) := fun c =>
    b₄ (by have := c.val.1.is_lt; lia : ((c.val.1 : ℕ) : ℤ) + (m - c.val.1 : ℕ) = m)
      (x c.val.1 (seg 0 c.val.1 (by have := c.val.1.is_lt; lia) ≫ α))
      (b₃ (by have := c.val.2.is_lt; have : (c.val.1 : ℕ) ≤ c.val.2 := c.2; lia :
          ((c.val.2 - c.val.1 : ℕ) : ℤ) + (m - c.val.2 : ℕ) = (m - c.val.1 : ℕ))
        (y (c.val.2 - c.val.1) (seg c.val.1 (c.val.2 - c.val.1)
          (by have := c.val.2.is_lt; have : (c.val.1 : ℕ) ≤ c.val.2 := c.2; lia) ≫ α))
        (z (m - c.val.2) (seg c.val.2 (m - c.val.2) (by have := c.val.2.is_lt; lia) ≫ α)))
  have hL : prod b₂ (prod b₁ x y) z m α = ∑ c : OuterCuts m, F (outerEquiv m c) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold prod
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h _ (by lia : _ = ((m - i : ℕ) : ℤ)) _ (by lia)]
    refine pairing_congr b₄ rfl rfl _ _ (heq_of_val rfl ?_)
      (heq_of_eq (pairing_congr b₃ rfl rfl _ _ (heq_of_val rfl ?_) (heq_of_val rfl ?_)))
    all_goals
      intro l h1 h2
      refine apply_congr α ?_
      simp [front, back, outerEquiv]
      first | (exact (Nat.zero_add _).symm) | rfl
  have hR : prod b₄ x (prod b₃ y z) m α = ∑ c : InnerCuts m, F (innerEquiv m c) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold prod
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine pairing_congr b₄ rfl rfl _ _ (heq_of_val rfl ?_)
      (heq_of_eq (pairing_congr b₃ ?_ ?_ _ _ (heq_of_val ?_ ?_) (heq_of_val ?_ ?_)))
    all_goals simp only [innerEquiv, Equiv.coe_fn_mk]
    any_goals lia
    all_goals
      intro l h1 h2
      refine apply_congr α ?_
      simp [front, back]
    all_goals first | lia | exact (Nat.zero_add _).symm
  rw [hL, hR, cut_sum_eq]

/-- The family of a left unit is a left unit. -/
theorem unit_prod {b : ComplexPairing M N N} {e : M.X 0}
    (h : ∀ ⦃q : ℤ⦄ (y : N.X q), b (zero_add q) e y = y) (y : SimplexFamily N n) :
    prod b (unit n e) y = y := by
  funext m α
  refine (Finset.sum_eq_single (0 : Fin (m + 1)) (fun p _ hp => ?_) (by simp)).trans ?_
  · rw [unit_of_ne e fun h => hp (Fin.ext h), map_zero, LinearMap.zero_apply]
  · refine Eq.trans (pairing_congr b rfl rfl _ _ HEq.rfl (heq_of_val rfl ?_)) (h (y m α))
    exact fun l h1 h2 => apply_congr α (Nat.zero_add _)

/-- The family of a right unit is a right unit. -/
theorem prod_unit {b : ComplexPairing M N M} {e : N.X 0}
    (h : ∀ ⦃q : ℤ⦄ (x : M.X q), b (add_zero q) x e = x) (x : SimplexFamily M n) :
    prod b x (unit n e) = x := by
  funext m α
  refine (Finset.sum_eq_single (Fin.last m) (fun p _ hp => ?_) (by simp)).trans ?_
  · rw [unit_of_ne e (by have := Fin.val_lt_last hp; lia), map_zero]
  · refine Eq.trans (pairing_congr b rfl (by simp) _ _ (heq_of_val rfl ?_) ?_) (h (x m α))
    · exact fun l h1 h2 => apply_congr α (by simp [front, seg])
    · have : ∀ (a : ℕ) (w : ⦋a⦌ ⟶ ⦋n⦌), a = 0 → HEq (unit n e a w) e := by
        rintro _ w rfl; rfl
      exact this _ _ (by simp)

end Algebra

end DoldKan.SimplexFamily

end HigherAlgebra
