module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Pairings of chain complexes of modules

Let `k` be a commutative ring and let `M`, `N`, `P` be chain complexes of `k`-modules, indexed by
the integers. A pairing consists of bilinear maps `M.X p × N.X q → P.X n` for `p + q = n`. The
degree `n` is a separate variable, so that no casts between `p + q + r` and `p + (q + r)` occur.

A pairing satisfies the Leibniz rule if `d (x y) = (d x) y + (-1) ^ p x (d y)` for `x` of degree
`p`. It is a tensor product if it satisfies the Leibniz rule and identifies `P.X n` with the direct
sum of the modules `M.X p ⊗[k] N.X q` with `p + q = n`. Chain maps out of a tensor product are the
same as pairings with the Leibniz rule. The proofs use only this description of the tensor product,
not a construction.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum TensorProduct

universe v u

namespace HigherAlgebra

variable {k : Type u} [CommRing k]

/-- Bilinear maps `M.X p × N.X q → P.X n` for all integers with `p + q = n`. -/
abbrev ComplexPairing (M N P : ChainComplex (ModuleCat.{v} k) ℤ) : Type v :=
  ∀ ⦃p q n : ℤ⦄, p + q = n → (M.X p →ₗ[k] N.X q →ₗ[k] P.X n)

namespace ComplexPairing

variable {M N P T : ChainComplex (ModuleCat.{v} k) ℤ}

/-- The Leibniz rule for a pairing of chain complexes. -/
def IsLeibniz (b : ComplexPairing M N P) : Prop :=
  ∀ ⦃p q n : ℤ⦄ (h : p + q = n) (x : M.X p) (y : N.X q),
    P.d n (n - 1) (b h x y) =
      b (by lia : p - 1 + q = n - 1) (M.d p (p - 1) x) y +
        p.negOnePow • b (by lia : p + (q - 1) = n - 1) x (N.d q (q - 1) y)

/-- A pairing exhibits `T` as the tensor product of `M` and `N` if it satisfies the Leibniz rule
and if `T.X n` is the direct sum of the modules `M.X p ⊗[k] N.X q` with `p + q = n`. -/
structure IsTensor (t : ComplexPairing M N T) : Prop where
  /-- The Leibniz rule. -/
  isLeibniz : t.IsLeibniz
  /-- Every degree is the direct sum of the tensor products of the modules. -/
  bijective (n : ℤ) : Function.Bijective
    (DirectSum.toModule k {i : ℤ × ℤ // i.1 + i.2 = n} (T.X n)
      (fun i => TensorProduct.lift (t i.2)) :
      (⨁ i : {i : ℤ × ℤ // i.1 + i.2 = n}, M.X i.1.1 ⊗[k] N.X i.1.2) → T.X n)

/-- The Leibniz rule with arbitrary names for the degrees. -/
theorem IsLeibniz.d_apply {b : ComplexPairing M N P} (hb : b.IsLeibniz) {p q n m a c : ℤ}
    (h : p + q = n) (ha : a + q = m) (hc : p + c = m) (x : M.X p) (y : N.X q) :
    P.d n m (b h x y) = b ha (M.d p a x) y + p.negOnePow • b hc x (N.d q c y) := by
  by_cases hm : m = n - 1
  · obtain rfl := hm
    obtain rfl : a = p - 1 := by lia
    obtain rfl : c = q - 1 := by lia
    exact hb h x y
  · rw [P.shape, M.shape, N.shape]
    · simp
    all_goals simp only [ComplexShape.down_Rel]; lia

/-- The pairing in the opposite order, with the sign `(-1) ^ (p * q)` in degrees `p` and `q`. -/
def swap (b : ComplexPairing M N P) : ComplexPairing N M P := fun p q _ h =>
  (p * q).negOnePow • (b ((add_comm q p).trans h)).flip

/-- The pairing in the opposite order on elements. -/
theorem swap_apply (b : ComplexPairing M N P) {p q n : ℤ} (h : p + q = n) (h' : q + p = n)
    (y : N.X p) (x : M.X q) : b.swap h y x = (p * q).negOnePow • b h' x y :=
  rfl

/-- Changing the order twice gives the original pairing. -/
@[simp]
theorem swap_swap (b : ComplexPairing M N P) : b.swap.swap = b := by
  funext p q n h
  ext x y
  rw [swap_apply _ h (by lia), swap_apply _ _ h, mul_comm q p, smul_smul, Int.units_mul_self,
    one_smul]

/-- If a pairing satisfies the Leibniz rule, then so does the pairing in the opposite order with the
sign `(-1) ^ (p * q)`. -/
theorem IsLeibniz.swap {b : ComplexPairing M N P} (hb : b.IsLeibniz) : b.swap.IsLeibniz := by
  intro p q n h y x
  have h' : q + p = n := by lia
  have h1 : q - 1 + p = n - 1 := by lia
  have h2 : q + (p - 1) = n - 1 := by lia
  have e1 : (p * q).negOnePow * q.negOnePow = ((p - 1) * q).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨q, by ring⟩
  have e2 : p.negOnePow * (p * (q - 1)).negOnePow = (p * q).negOnePow := by
    rw [← Int.negOnePow_add]
    congr 1
    ring
  rw [swap_apply b h h', swap_apply b _ h2, swap_apply b _ h1,
    LinearMap.map_smul_of_tower (P.d n (n - 1)).hom, hb.d_apply h' h1 h2, smul_add, smul_smul,
    smul_smul, e1, e2, add_comm]

/-- A chain map commutes with the differentials, on elements. -/
theorem d_hom_apply (f : M ⟶ N) (n m : ℤ) (x : M.X n) :
    N.d n m (f.f n x) = f.f m (M.d n m x) := by
  rw [← ConcreteCategory.comp_apply, f.comm, ConcreteCategory.comp_apply]

/-- Chain maps are equal if they agree on elements. -/
theorem complexHom_ext {f g : M ⟶ N} (h : ∀ n (x : M.X n), f.f n x = g.f n x) : f = g := by
  ext n x
  exact h n x

namespace IsTensor

variable {t : ComplexPairing M N T}

/-- The inclusion of a summand, in terms of the pairing. -/
private theorem toModule_lof (t : ComplexPairing M N T) {n : ℤ}
    (i : {i : ℤ × ℤ // i.1 + i.2 = n}) (x : M.X i.1.1 ⊗[k] N.X i.1.2) :
    DirectSum.toModule k {i : ℤ × ℤ // i.1 + i.2 = n} (T.X n) (fun i => TensorProduct.lift (t i.2))
      (DirectSum.lof k _ (fun i : {i : ℤ × ℤ // i.1 + i.2 = n} => M.X i.1.1 ⊗[k] N.X i.1.2) i x) =
      TensorProduct.lift (t i.2) x :=
  DirectSum.toModule_lof (φ := fun i : {i : ℤ × ℤ // i.1 + i.2 = n} => TensorProduct.lift (t i.2))
    k i x

/-- A property of the elements of a tensor product holds for all elements if it holds for the
elements `t h x y` and is preserved by sums. -/
@[elab_as_elim]
theorem induction_on (ht : t.IsTensor) {n : ℤ} {C : T.X n → Prop} (z : T.X n) (zero : C 0)
    (add : ∀ x y, C x → C y → C (x + y))
    (tmul : ∀ p q (h : p + q = n) (x : M.X p) (y : N.X q), C (t h x y)) : C z := by
  classical
  obtain ⟨z, rfl⟩ := (ht.bijective n).2 z
  induction z using DirectSum.induction_on with
  | zero => simpa using zero
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | of i x =>
    refine (congrArg C (toModule_lof t i x)).mpr ?_
    induction x using TensorProduct.inductionOn with
    | tmul x y => simpa using tmul _ _ i.2 x y
    | add x y hx hy => rw [map_add]; exact add _ _ hx hy

/-- The linear map on a degree of a tensor product given by a family of bilinear maps. -/
noncomputable def lift (ht : t.IsTensor) {n : ℤ} {V : Type*} [AddCommGroup V] [Module k V]
    (β : ∀ p q, p + q = n → (M.X p →ₗ[k] N.X q →ₗ[k] V)) : T.X n →ₗ[k] V := by
  classical
  exact (DirectSum.toModule k {i : ℤ × ℤ // i.1 + i.2 = n} V
      (fun i => TensorProduct.lift (β _ _ i.2))).comp
    (LinearEquiv.ofBijective (DirectSum.toModule k {i : ℤ × ℤ // i.1 + i.2 = n} (T.X n)
      (fun i => TensorProduct.lift (t i.2))) (ht.bijective n)).symm.toLinearMap

/-- The value of `lift` on the elements `t h x y`. -/
@[simp]
theorem lift_apply (ht : t.IsTensor) {n : ℤ} {V : Type*} [AddCommGroup V] [Module k V]
    (β : ∀ p q, p + q = n → (M.X p →ₗ[k] N.X q →ₗ[k] V)) {p q : ℤ} (h : p + q = n) (x : M.X p)
    (y : N.X q) : ht.lift β (t h x y) = β p q h x y := by
  classical
  have : t h x y = LinearEquiv.ofBijective _ (ht.bijective n)
      (DirectSum.lof k _ (fun i : {i : ℤ × ℤ // i.1 + i.2 = n} => M.X i.1.1 ⊗[k] N.X i.1.2)
        ⟨(p, q), h⟩ (x ⊗ₜ y)) := by
    rw [LinearEquiv.ofBijective_apply, toModule_lof]
    simp
  rw [lift, LinearMap.comp_apply, this, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    DirectSum.toModule_lof]
  simp

/-- Chain maps out of a tensor product are determined by their values on the elements `t h x y`. -/
theorem hom_ext (ht : t.IsTensor) {f g : T ⟶ P}
    (h : ∀ ⦃p q n : ℤ⦄ (h : p + q = n) (x : M.X p) (y : N.X q),
      f.f n (t h x y) = g.f n (t h x y)) : f = g :=
  complexHom_ext fun n z => by
    induction z using ht.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p q h' x y => exact h h' x y

/-- The chain map out of a tensor product given by a pairing with the Leibniz rule. -/
noncomputable def desc (ht : t.IsTensor) (b : ComplexPairing M N P) (hb : b.IsLeibniz) :
    T ⟶ P where
  f n := ModuleCat.ofHom (ht.lift (n := n) (V := P.X n) fun _ _ h => b h)
  comm' i j _ := by
    ext z
    change P.d i j (ht.lift (fun _ _ h => b h) z) = ht.lift (fun _ _ h => b h) (T.d i j z)
    induction z using ht.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p q h x y =>
      have h1 : j - q + q = j := by lia
      have h2 : p + (j - p) = j := by lia
      rw [lift_apply, ht.isLeibniz.d_apply h h1 h2, hb.d_apply h h1 h2, map_add,
        LinearMap.map_smul_of_tower, lift_apply, lift_apply]

/-- The value of `desc` on the elements `t h x y`. -/
@[simp]
theorem desc_apply (ht : t.IsTensor) (b : ComplexPairing M N P) (hb : b.IsLeibniz) {p q n : ℤ}
    (h : p + q = n) (x : M.X p) (y : N.X q) : (ht.desc b hb).f n (t h x y) = b h x y :=
  ht.lift_apply (V := P.X n) (fun _ _ h => b h) h x y

/-- A pairing satisfies the Leibniz rule exactly when it comes from a chain map out of the tensor
product. The chain map is unique by `hom_ext`. -/
theorem isLeibniz_iff_exists_hom (ht : t.IsTensor) (b : ComplexPairing M N P) :
    b.IsLeibniz ↔ ∃ m : T ⟶ P, ∀ ⦃p q n : ℤ⦄ (h : p + q = n) (x : M.X p) (y : N.X q),
      m.f n (t h x y) = b h x y := by
  refine ⟨fun hb => ⟨ht.desc b hb, fun _ _ _ => ht.desc_apply b hb⟩, ?_⟩
  rintro ⟨m, hm⟩ p q n h x y
  rw [← hm, d_hom_apply, ht.isLeibniz h, map_add, ← hm, ← hm]
  congr 1
  exact LinearMap.map_smul_of_tower (m.f (n - 1)).hom _ _

end IsTensor

end ComplexPairing

end HigherAlgebra
