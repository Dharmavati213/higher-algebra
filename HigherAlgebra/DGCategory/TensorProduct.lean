module

public import HigherAlgebra.DGCategory.Pairing

/-!
# The tensor product of chain complexes of modules

For chain complexes `M` and `N` of `k`-modules, indexed by the integers, we construct a chain
complex `tensorComplex M N` and a pairing `tensorMk M N` that is a tensor product in the sense of
`ComplexPairing.IsTensor`. The modules `M.X p` and `N.X q` may lie in any universe `v`, also if the
ring `k` lies in a larger one. In degree `n` the complex is the direct sum of the tensor products
`M.X p ⊗[k] N.X q` with `p + q = n`.

The body of the construction is not exposed. Use `isTensor_tensorMk` and the results on
`ComplexPairing.IsTensor`.
-/

public section

open CategoryTheory
open scoped DirectSum TensorProduct

universe v u

namespace HigherAlgebra

variable {k : Type u} [CommRing k] (M N : ChainComplex (ModuleCat.{v} k) ℤ)

/-- The module in degree `n` of the tensor product. -/
private abbrev TensorX (n : ℤ) : Type v :=
  ⨁ i : {i : ℤ × ℤ // i.1 + i.2 = n}, M.X i.1.1 ⊗[k] N.X i.1.2

/-- The pairing with values in the modules `TensorX M N n`. -/
private noncomputable def toTensorX {p q n : ℤ} (h : p + q = n) :
    M.X p →ₗ[k] N.X q →ₗ[k] TensorX M N n :=
  (TensorProduct.mk k _ _).compr₂ (DirectSum.lof k {i : ℤ × ℤ // i.1 + i.2 = n}
    (fun i => M.X i.1.1 ⊗[k] N.X i.1.2) ⟨(p, q), h⟩)

private theorem toModule_toTensorX {n : ℤ} {V : Type v} [AddCommGroup V] [Module k V]
    (β : ∀ i : {i : ℤ × ℤ // i.1 + i.2 = n}, M.X i.1.1 ⊗[k] N.X i.1.2 →ₗ[k] V) {p q : ℤ}
    (h : p + q = n) (x : M.X p) (y : N.X q) :
    DirectSum.toModule k _ V β (toTensorX M N h x y) = β ⟨(p, q), h⟩ (x ⊗ₜ y) := by
  rw [toTensorX, LinearMap.compr₂_apply, TensorProduct.mk_apply, DirectSum.toModule_lof]

variable {M N} in
private theorem tensorX_ext {n : ℤ} {V : Type v} [AddCommGroup V] [Module k V]
    {f g : TensorX M N n →ₗ[k] V}
    (h : ∀ p q (h : p + q = n) x y, f (toTensorX M N h x y) = g (toTensorX M N h x y)) : f = g :=
  DirectSum.linearMap_ext _ fun i => TensorProduct.ext' fun x y => h _ _ i.2 x y

/-- The differential of the tensor product. -/
private noncomputable def tensorD (n m : ℤ) : TensorX M N n →ₗ[k] TensorX M N m :=
  DirectSum.toModule k _ _ fun i => TensorProduct.lift
    ((toTensorX M N (by lia : m - i.1.2 + i.1.2 = m)).comp (M.d i.1.1 (m - i.1.2)).hom +
      i.1.1.negOnePow • (toTensorX M N (by lia : i.1.1 + (m - i.1.1) = m)).compl₂
        (N.d i.1.2 (m - i.1.1)).hom)

private theorem tensorD_apply {p q n m a c : ℤ} (h : p + q = n) (ha : a + q = m)
    (hc : p + c = m) (x : M.X p) (y : N.X q) :
    tensorD M N n m (toTensorX M N h x y) = toTensorX M N ha (M.d p a x) y +
      p.negOnePow • toTensorX M N hc x (N.d q c y) := by
  obtain rfl : a = m - q := by lia
  obtain rfl : c = m - p := by lia
  rw [tensorD, toModule_toTensorX]
  rfl

/-- The tensor product of two chain complexes of modules. It is characterized by
`isTensor_tensorMk`. -/
noncomputable def tensorComplex : ChainComplex (ModuleCat.{v} k) ℤ where
  X n := ModuleCat.of k (TensorX M N n)
  d n m := ModuleCat.ofHom (tensorD M N n m)
  shape n m h := by
    ext1
    refine tensorX_ext fun p q h' x y => ?_
    simp only [ComplexShape.down_Rel] at h
    rw [ModuleCat.hom_ofHom, tensorD_apply M N h' (by lia : m - q + q = m)
      (by lia : p + (m - p) = m), M.shape, N.shape]
    · simp
    all_goals simp only [ComplexShape.down_Rel]; lia
  d_comp_d' n m l h1 h2 := by
    ext1
    refine tensorX_ext fun p q h' x y => ?_
    simp only [ComplexShape.down_Rel] at h1 h2
    have e1 : M.d (p - 1) (p - 2) (M.d p (p - 1) x) = 0 := by
      rw [← ConcreteCategory.comp_apply, M.d_comp_d]; rfl
    have e2 : N.d (q - 1) (q - 2) (N.d q (q - 1) y) = 0 := by
      rw [← ConcreteCategory.comp_apply, N.d_comp_d]; rfl
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      tensorD_apply M N h' (by lia : p - 1 + q = m) (by lia : p + (q - 1) = m), map_add,
      LinearMap.map_smul_of_tower,
      tensorD_apply M N _ (by lia : p - 2 + q = l) (by lia : p - 1 + (q - 1) = l),
      tensorD_apply M N _ (by lia : p - 1 + (q - 1) = l) (by lia : p + (q - 2) = l),
      e1, e2, Int.negOnePow_sub]
    simp

/-- The element `x ⊗ y` of the tensor product of two chain complexes, as a pairing. -/
noncomputable def tensorMk : ComplexPairing M N (tensorComplex M N) :=
  fun _ _ _ h => toTensorX M N h

/-- The pairing `tensorMk M N` is a tensor product of the chain complexes `M` and `N`. -/
theorem isTensor_tensorMk : (tensorMk M N).IsTensor where
  isLeibniz _ _ _ h x y := tensorD_apply M N h _ _ x y
  bijective n := by
    have : DirectSum.toModule k {i : ℤ × ℤ // i.1 + i.2 = n} (TensorX M N n)
        (fun i => TensorProduct.lift (toTensorX M N i.2)) = LinearMap.id :=
      tensorX_ext fun p q h x y => by
        rw [toModule_toTensorX]
        rfl
    exact (congrArg (fun f : TensorX M N n →ₗ[k] TensorX M N n => Function.Bijective f) this).mpr
      Function.bijective_id

end HigherAlgebra
