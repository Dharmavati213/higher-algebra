module

public import HigherAlgebra.DGCategory.TensorProduct
public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Algebra.Homology.Single

/-!
# The monoidal category of chain complexes of modules

Let `k` be a commutative ring in the universe `u`. The chain complexes of `k`-modules in the
universe `max u v`, indexed by the integers, form a monoidal category. The tensor product is
`tensorComplex` and the unit is `k` in degree `0`. The tensor product of maps, the associator and
the unitors have the usual values on elements `x ⊗ y`, without signs.

Mathlib has a monoidal structure on `HomologicalComplex` for complex shapes with `TensorSigns` and
for a monoidal category of coefficients. At present this does not apply here. There is no instance
of `TensorSigns` for chain complexes indexed by the integers, and the category of modules is
monoidal in Mathlib only if the modules lie in the same universe as the ring.

The structure is the scoped instance `ModuleComplex.monoidalCategory`, available after
`open scoped HigherAlgebra.ModuleComplex`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u

namespace HigherAlgebra

variable {k : Type u} [CommRing k]

section Tensor

variable {M M' N N' P : ChainComplex (ModuleCat.{v} k) ℤ}

/-- The tensor product of two chain maps. -/
noncomputable def tensorComplexMap (φ : M ⟶ M') (ψ : N ⟶ N') :
    tensorComplex M N ⟶ tensorComplex M' N' :=
  (isTensor_tensorMk M N).desc
    (fun p q _ h => ((tensorMk M' N' h).comp (φ.f p).hom).compl₂ (ψ.f q).hom) (by
      intro p q n h x y
      refine ((isTensor_tensorMk M' N').isLeibniz h _ _).trans ?_
      rw [ComplexPairing.d_hom_apply, ComplexPairing.d_hom_apply]
      rfl)

/-- The tensor product of two chain maps on elements. -/
@[simp]
theorem tensorComplexMap_tensorMk (φ : M ⟶ M') (ψ : N ⟶ N') {p q n : ℤ} (h : p + q = n)
    (x : M.X p) (y : N.X q) :
    (tensorComplexMap φ ψ).f n (tensorMk M N h x y) = tensorMk M' N' h (φ.f p x) (ψ.f q y) :=
  (isTensor_tensorMk M N).desc_apply ..

/-- The pairing `(x ⊗ y, z) ↦ x ⊗ (y ⊗ z)`. -/
private noncomputable def assocPairing :
    ComplexPairing (tensorComplex M N) P (tensorComplex M (tensorComplex N P)) := fun _ r n h =>
  (isTensor_tensorMk M N).lift (V := P.X r →ₗ[k] (tensorComplex M (tensorComplex N P)).X n)
    fun p q h' => LinearMap.mk₂ k
      (fun x y => (tensorMk M (tensorComplex N P) (by lia : p + (q + r) = n) x).comp
        (tensorMk N P rfl y))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)

private theorem assocPairing_tensorMk {p q r a b n : ℤ} (hpq : p + q = a) (hqr : q + r = b)
    (ha : a + r = n) (hb : p + b = n) (x : M.X p) (y : N.X q) (z : P.X r) :
    assocPairing ha (tensorMk M N hpq x y) z =
      tensorMk M (tensorComplex N P) hb x (tensorMk N P hqr y z) := by
  subst hqr
  rw [assocPairing, ComplexPairing.IsTensor.lift_apply]
  rfl

private theorem isLeibniz_assocPairing :
    (assocPairing (M := M) (N := N) (P := P)).IsLeibniz := by
  intro a r n h u z
  induction u using (isTensor_tensorMk M N).induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy, smul_add]
    abel
  | tmul p q h' x y =>
    have h1 : p + (q + r) = n := by lia
    have h2 : p - 1 + (q + r) = n - 1 := by lia
    have h3 : p + (q + r - 1) = n - 1 := by lia
    have h4 : q - 1 + r = q + r - 1 := by lia
    have h5 : q + (r - 1) = q + r - 1 := by lia
    rw [assocPairing_tensorMk h' rfl h h1, (isTensor_tensorMk _ _).isLeibniz.d_apply h1 h2 h3,
      (isTensor_tensorMk _ _).isLeibniz.d_apply rfl h4 h5,
      (isTensor_tensorMk _ _).isLeibniz.d_apply h' (by lia : p - 1 + q = a - 1)
        (by lia : p + (q - 1) = a - 1),
      map_add, map_add, LinearMap.add_apply, LinearMap.map_smul_of_tower,
      LinearMap.map_smul_of_tower, LinearMap.smul_apply, assocPairing_tensorMk _ rfl _ h2,
      assocPairing_tensorMk _ h4 _ h3, assocPairing_tensorMk _ h5 _ h3, smul_add, smul_smul,
      ← Int.negOnePow_add, h', add_assoc]

/-- The pairing `(x, y ⊗ z) ↦ (x ⊗ y) ⊗ z`. -/
private noncomputable def assocInvPairing :
    ComplexPairing M (tensorComplex N P) (tensorComplex (tensorComplex M N) P) := fun p _ n h =>
  ((isTensor_tensorMk N P).lift (V := M.X p →ₗ[k] (tensorComplex (tensorComplex M N) P).X n)
    fun q r h' => LinearMap.mk₂ k
      (fun y z => ((tensorMk (tensorComplex M N) P (by lia : p + q + r = n)).flip z).comp
        ((tensorMk M N rfl).flip y))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)).flip

private theorem assocInvPairing_tensorMk {p q r a b n : ℤ} (hpq : p + q = a) (hqr : q + r = b)
    (ha : a + r = n) (hb : p + b = n) (x : M.X p) (y : N.X q) (z : P.X r) :
    assocInvPairing hb x (tensorMk N P hqr y z) =
      tensorMk (tensorComplex M N) P ha (tensorMk M N hpq x y) z := by
  subst hpq
  rw [assocInvPairing, LinearMap.flip_apply, ComplexPairing.IsTensor.lift_apply]
  rfl

private theorem isLeibniz_assocInvPairing :
    (assocInvPairing (M := M) (N := N) (P := P)).IsLeibniz := by
  intro p b n h x u
  induction u using (isTensor_tensorMk N P).induction_on with
  | zero => simp only [map_zero, smul_zero, add_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add]
    abel
  | tmul q r h' y z =>
    have h1 : p + q + r = n := by lia
    have h2 : p + q - 1 + r = n - 1 := by lia
    have h3 : p + q + (r - 1) = n - 1 := by lia
    have h4 : p - 1 + q = p + q - 1 := by lia
    have h5 : p + (q - 1) = p + q - 1 := by lia
    rw [assocInvPairing_tensorMk rfl h' h1 h, (isTensor_tensorMk _ _).isLeibniz.d_apply h1 h2 h3,
      (isTensor_tensorMk _ _).isLeibniz.d_apply rfl h4 h5,
      (isTensor_tensorMk _ _).isLeibniz.d_apply h' (by lia : q - 1 + r = b - 1)
        (by lia : q + (r - 1) = b - 1),
      map_add, map_add, LinearMap.add_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
      LinearMap.map_smul_of_tower, assocInvPairing_tensorMk h4 _ h2,
      assocInvPairing_tensorMk h5 _ h2, assocInvPairing_tensorMk rfl _ h3, smul_add, smul_smul,
      ← Int.negOnePow_add, add_assoc]

/-- Chain maps out of a threefold tensor product are determined by their values on the elements
`(x ⊗ y) ⊗ z`. -/
theorem tensorComplex_hom_ext₃ {K L R : ChainComplex (ModuleCat.{v} k) ℤ}
    {f g : tensorComplex (tensorComplex K L) R ⟶ P}
    (H : ∀ {p q r a n : ℤ} (h : p + q = a) (h' : a + r = n) (x : K.X p) (y : L.X q) (z : R.X r),
      f.f n (tensorMk _ R h' (tensorMk K L h x y) z) =
        g.f n (tensorMk _ R h' (tensorMk K L h x y) z)) : f = g := by
  refine (isTensor_tensorMk _ _).hom_ext fun a r n h u z => ?_
  induction u using (isTensor_tensorMk K L).induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul p q h' x y => exact H h' h x y z

/-- Chain maps out of a threefold tensor product are determined by their values on the elements
`x ⊗ (y ⊗ z)`. -/
theorem tensorComplex_hom_ext₃' {K L R : ChainComplex (ModuleCat.{v} k) ℤ}
    {f g : tensorComplex K (tensorComplex L R) ⟶ P}
    (H : ∀ {p q r a n : ℤ} (h : q + r = a) (h' : p + a = n) (x : K.X p) (y : L.X q) (z : R.X r),
      f.f n (tensorMk K _ h' x (tensorMk L R h y z)) =
        g.f n (tensorMk K _ h' x (tensorMk L R h y z))) : f = g := by
  refine (isTensor_tensorMk _ _).hom_ext fun p a n h x u => ?_
  induction u using (isTensor_tensorMk L R).induction_on with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul q r h' y z => exact H h' h x y z

/-- Chain maps out of a fourfold tensor product are determined by their values on the elements
`((w ⊗ x) ⊗ y) ⊗ z`. -/
private theorem tensorComplex_hom_ext₄ {J K L R : ChainComplex (ModuleCat.{v} k) ℤ}
    {f g : tensorComplex (tensorComplex (tensorComplex J K) L) R ⟶ P}
    (H : ∀ {p q r s a b n : ℤ} (h : p + q = a) (h' : a + r = b) (h'' : b + s = n) (w : J.X p)
      (x : K.X q) (y : L.X r) (z : R.X s),
      f.f n (tensorMk _ R h'' (tensorMk _ L h' (tensorMk J K h w x) y) z) =
        g.f n (tensorMk _ R h'' (tensorMk _ L h' (tensorMk J K h w x) y) z)) : f = g := by
  refine tensorComplex_hom_ext₃ fun {a r s b n} h h' u y z => ?_
  induction u using (isTensor_tensorMk J K).induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul p q h'' w x => exact H h'' h h' w x y z

private theorem comp_f_apply {K L R : ChainComplex (ModuleCat.{v} k) ℤ} (f : K ⟶ L) (g : L ⟶ R)
    (n : ℤ) (x : K.X n) : (f ≫ g).f n x = g.f n (f.f n x) :=
  rfl

private theorem id_f_apply {K : ChainComplex (ModuleCat.{v} k) ℤ} (n : ℤ) (x : K.X n) :
    (𝟙 K : K ⟶ K).f n x = x :=
  rfl

private theorem inv_f_apply {K L : ChainComplex (ModuleCat.{v} k) ℤ} (e : K ≅ L) {n : ℤ}
    {x : K.X n} {y : L.X n} (h : e.hom.f n x = y) : e.inv.f n y = x := by
  rw [← h, ← comp_f_apply, e.hom_inv_id, id_f_apply]

variable (M N P) in
/-- The associativity isomorphism `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`. -/
@[no_expose]
noncomputable def tensorComplexAssoc :
    tensorComplex (tensorComplex M N) P ≅ tensorComplex M (tensorComplex N P) where
  hom := (isTensor_tensorMk _ _).desc assocPairing isLeibniz_assocPairing
  inv := (isTensor_tensorMk _ _).desc assocInvPairing isLeibniz_assocInvPairing
  hom_inv_id := tensorComplex_hom_ext₃ fun h h' x y z => by
    rw [comp_f_apply, id_f_apply, ComplexPairing.IsTensor.desc_apply,
      assocPairing_tensorMk h rfl h' (by lia), ComplexPairing.IsTensor.desc_apply,
      assocInvPairing_tensorMk h rfl h']
  inv_hom_id := tensorComplex_hom_ext₃' fun h h' x y z => by
    rw [comp_f_apply, id_f_apply, ComplexPairing.IsTensor.desc_apply,
      assocInvPairing_tensorMk rfl h (by lia) h', ComplexPairing.IsTensor.desc_apply,
      assocPairing_tensorMk rfl h _ h']

/-- The associativity isomorphism on elements. -/
theorem tensorComplexAssoc_tensorMk {p q r a b n : ℤ} (hpq : p + q = a) (hqr : q + r = b)
    (ha : a + r = n) (hb : p + b = n) (x : M.X p) (y : N.X q) (z : P.X r) :
    (tensorComplexAssoc M N P).hom.f n (tensorMk _ _ ha (tensorMk M N hpq x y) z) =
      tensorMk M (tensorComplex N P) hb x (tensorMk N P hqr y z) :=
  ((isTensor_tensorMk _ _).desc_apply assocPairing isLeibniz_assocPairing ha _ z).trans
    (assocPairing_tensorMk hpq hqr ha hb x y z)

end Tensor

section Unit

variable (k) in
/-- The unit of the tensor product, which is the ring `k` in degree `0`. -/
@[no_expose]
noncomputable def unitComplex : ChainComplex (ModuleCat.{max u v} k) ℤ :=
  (HomologicalComplex.single _ _ 0).obj (ModuleCat.of k (ULift.{v} k))

/-- The degree `0` part of the unit complex is the ring `k`. -/
private noncomputable def unitEquiv : (unitComplex.{v} k).X 0 ≃ₗ[k] k :=
  (HomologicalComplex.singleObjXSelf _ 0 _).toLinearEquiv.trans ULift.moduleEquiv

variable (k) in
/-- The generator of the unit complex. -/
@[no_expose]
noncomputable def unitGen : (unitComplex.{v} k).X 0 :=
  unitEquiv.symm 1

private theorem unitEquiv_unitGen : unitEquiv (unitGen.{v} k) = 1 :=
  unitEquiv.apply_symm_apply 1

/-- The degree `0` part of the unit complex is free on `unitGen k`. -/
theorem bijective_smul_unitGen : Function.Bijective fun a : k => a • unitGen.{v} k := by
  convert (unitEquiv.{v} (k := k)).symm.bijective using 2 with a
  rw [LinearEquiv.eq_symm_apply, map_smul, unitEquiv_unitGen, smul_eq_mul, mul_one]

variable (k) in
/-- The unit complex is zero in degrees different from `0`. -/
theorem subsingleton_unitComplex {n : ℤ} (hn : n ≠ 0) : Subsingleton ((unitComplex.{v} k).X n) :=
  ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)

/-- A statement on the elements of the unit complex can be checked on zero and on the multiples of
the generator. -/
private theorem unit_cases {C : ∀ p : ℤ, (unitComplex.{v} k).X p → Prop} (zero : ∀ p, C p 0)
    (smul : ∀ c : k, C 0 (c • unitGen k)) (p : ℤ) (a : (unitComplex.{v} k).X p) : C p a := by
  by_cases hp : p = 0
  · subst hp
    obtain ⟨c, rfl⟩ := bijective_smul_unitGen.2 a
    exact smul c
  · rw [(subsingleton_unitComplex k hp).elim a 0]
    exact zero p

/-- The differential of the unit complex is zero. -/
@[simp]
theorem unitComplex_d (n m : ℤ) : (unitComplex.{v} k).d n m = 0 :=
  HomologicalComplex.single_obj_d ..

variable {M N P : ChainComplex (ModuleCat.{max u v} k) ℤ}

/-- The identification of two degrees of a complex which are equal, and zero for other degrees. -/
private noncomputable def degreeCast (M : ChainComplex (ModuleCat.{max u v} k) ℤ) (p n : ℤ) :
    M.X p →ₗ[k] M.X n :=
  if h : p = n then (M.XIsoOfEq h).hom.hom else 0

private theorem degreeCast_self (p : ℤ) (x : M.X p) : degreeCast M p p x = x := by
  simp [degreeCast]

/-- The pairing `(a, x) ↦ a x` for `a` in the unit complex. -/
private noncomputable def unitPairing (M : ChainComplex (ModuleCat.{max u v} k) ℤ) :
    ComplexPairing (unitComplex.{v} k) M M := fun p q n _ =>
  ((LinearMap.lsmul k (M.X n)).comp
    (unitEquiv.{v}.toLinearMap.comp (degreeCast _ p 0))).compl₂ (degreeCast M q n)

private theorem unitPairing_unitGen {n : ℤ} (h : 0 + n = n) (x : M.X n) :
    unitPairing.{v} M h (unitGen k) x = x := by
  change unitEquiv.{v} (degreeCast _ 0 0 (unitGen.{v} k)) • degreeCast M n n x = x
  rw [degreeCast_self, degreeCast_self, unitEquiv_unitGen, one_smul]

private theorem isLeibniz_unitPairing : (unitPairing.{v} M).IsLeibniz := by
  intro p q n h a x
  rw [unitComplex_d]
  induction p, a using unit_cases with
  | zero p => simp
  | smul c =>
    obtain rfl : q = n := by lia
    simp [unitPairing_unitGen]

/-- The pairing `(x, a) ↦ a x` for `a` in the unit complex. -/
private noncomputable def unitPairing' (M : ChainComplex (ModuleCat.{max u v} k) ℤ) :
    ComplexPairing M (unitComplex.{v} k) M := fun p _ n h =>
  (unitPairing.{v} M (by lia : _ + p = n)).flip

private theorem unitPairing'_unitGen {n : ℤ} (h : n + 0 = n) (x : M.X n) :
    unitPairing'.{v} M h x (unitGen k) = x :=
  unitPairing_unitGen.{v} (zero_add n) x

private theorem isLeibniz_unitPairing' : (unitPairing'.{v} M).IsLeibniz := by
  intro p q n h x a
  rw [unitComplex_d]
  induction q, a using unit_cases with
  | zero p => simp
  | smul c =>
    obtain rfl : p = n := by lia
    simp [unitPairing'_unitGen]

/-- The left unit isomorphism `1 ⊗ x ↦ x`. -/
@[no_expose]
noncomputable def tensorComplexLeftUnitor (M : ChainComplex (ModuleCat.{max u v} k) ℤ) :
    tensorComplex (unitComplex.{v} k) M ≅ M where
  hom := (isTensor_tensorMk _ _).desc (unitPairing.{v} M) isLeibniz_unitPairing
  inv :=
    { f := fun n => ModuleCat.ofHom (tensorMk (unitComplex.{v} k) M (zero_add n) (unitGen k))
      comm' := fun i j _ => by
        ext x
        refine ((isTensor_tensorMk _ _).isLeibniz.d_apply (zero_add i) (by lia : j - i + i = j)
          (zero_add j) (unitGen.{v} k) x).trans ?_
        simp }
  hom_inv_id := (isTensor_tensorMk _ _).hom_ext fun p q n h a x => by
    induction p, a using unit_cases with
    | zero p => simp
    | smul c =>
      obtain rfl : q = n := by lia
      simp only [map_smul, LinearMap.smul_apply]
      congr 1
      rw [comp_f_apply, id_f_apply, ComplexPairing.IsTensor.desc_apply, unitPairing_unitGen]
      rfl
  inv_hom_id := ComplexPairing.complexHom_ext fun n x =>
    ((isTensor_tensorMk _ _).desc_apply _ isLeibniz_unitPairing _ _ x).trans
      (unitPairing_unitGen _ x)

/-- The right unit isomorphism `x ⊗ 1 ↦ x`. -/
@[no_expose]
noncomputable def tensorComplexRightUnitor (M : ChainComplex (ModuleCat.{max u v} k) ℤ) :
    tensorComplex M (unitComplex.{v} k) ≅ M where
  hom := (isTensor_tensorMk _ _).desc _ (isLeibniz_unitPairing'.{v} (M := M))
  inv :=
    { f := fun n =>
        ModuleCat.ofHom ((tensorMk M (unitComplex.{v} k) (add_zero n)).flip (unitGen k))
      comm' := fun i j _ => by
        ext x
        refine ((isTensor_tensorMk _ _).isLeibniz.d_apply (add_zero i) (add_zero j)
          (by lia : i + (j - i) = j) x (unitGen.{v} k)).trans ?_
        simp }
  hom_inv_id := (isTensor_tensorMk _ _).hom_ext fun p q n h x a => by
    induction q, a using unit_cases with
    | zero p => simp
    | smul c =>
      obtain rfl : p = n := by lia
      simp only [map_smul]
      congr 1
      rw [comp_f_apply, id_f_apply, ComplexPairing.IsTensor.desc_apply, unitPairing'_unitGen]
      rfl
  inv_hom_id := ComplexPairing.complexHom_ext fun n x =>
    ((isTensor_tensorMk _ _).desc_apply _ isLeibniz_unitPairing' _ x _).trans
      (unitPairing'_unitGen _ x)

/-- The left unit isomorphism on elements. -/
theorem tensorComplexLeftUnitor_tensorMk {n : ℤ} (h : 0 + n = n) (x : M.X n) :
    (tensorComplexLeftUnitor.{v} M).hom.f n (tensorMk _ _ h (unitGen k) x) = x :=
  ((isTensor_tensorMk _ _).desc_apply _ isLeibniz_unitPairing h _ x).trans
    (unitPairing_unitGen h x)

/-- The right unit isomorphism on elements. -/
theorem tensorComplexRightUnitor_tensorMk {n : ℤ} (h : n + 0 = n) (x : M.X n) :
    (tensorComplexRightUnitor.{v} M).hom.f n (tensorMk _ _ h x (unitGen k)) = x :=
  ((isTensor_tensorMk _ _).desc_apply _ isLeibniz_unitPairing' h x _).trans
    (unitPairing'_unitGen h x)

/-- Chain maps out of the unit complex are determined by the image of the generator. -/
theorem unitComplex_hom_ext {f g : unitComplex.{v} k ⟶ P}
    (h : f.f 0 (unitGen k) = g.f 0 (unitGen k)) : f = g :=
  ComplexPairing.complexHom_ext fun p a => by
    induction p, a using unit_cases with
    | zero p => simp only [map_zero]
    | smul c => simp only [map_smul, h]

/-- An element of degree `0` is the image of the generator under a chain map from the unit complex
exactly when it is a cycle. -/
theorem d_eq_zero_iff_exists_unitComplex_hom (a : P.X 0) :
    P.d 0 (-1) a = 0 ↔ ∃ f : unitComplex.{v} k ⟶ P, f.f 0 (unitGen k) = a := by
  constructor
  · intro ha
    let φ : ModuleCat.of k (ULift.{v} k) ⟶ P.X 0 :=
      ModuleCat.ofHom ((LinearMap.toSpanSingleton k _ a).comp ULift.moduleEquiv.toLinearMap)
    refine ⟨HomologicalComplex.mkHomFromSingle φ fun j hj => ?_, ?_⟩
    · obtain rfl : j = -1 := by simp only [ComplexShape.down_Rel] at hj; lia
      ext c
      exact (map_smul (P.d 0 (-1)).hom c.down a).trans ((congrArg _ ha).trans (smul_zero _))
    · refine (ConcreteCategory.congr_hom (HomologicalComplex.mkHomFromSingle_f φ _) _).trans ?_
      change unitEquiv (unitGen.{v} k) • a = a
      rw [unitEquiv_unitGen, one_smul]
  · rintro ⟨f, rfl⟩
    rw [ComplexPairing.d_hom_apply, unitComplex_d]
    exact map_zero _

end Unit

section Coherence

variable {W X Y Z X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ : ChainComplex (ModuleCat.{max u v} k) ℤ}

private theorem tensorComplexMap_comp (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    tensorComplexMap f₁ f₂ ≫ tensorComplexMap g₁ g₂ = tensorComplexMap (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  (isTensor_tensorMk _ _).hom_ext fun p q n h x y => by
    simp only [comp_f_apply, tensorComplexMap_tensorMk]

private theorem tensorComplexAssoc_naturality (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    tensorComplexMap (tensorComplexMap f₁ f₂) f₃ ≫ (tensorComplexAssoc _ _ _).hom =
      (tensorComplexAssoc _ _ _).hom ≫ tensorComplexMap f₁ (tensorComplexMap f₂ f₃) :=
  tensorComplex_hom_ext₃ fun {p q r a n} h h' x y z => by
    have h'' : p + (q + r) = n := by lia
    simp only [comp_f_apply, tensorComplexMap_tensorMk, tensorComplexAssoc_tensorMk h rfl h' h'']

private theorem tensorComplexLeftUnitor_naturality (f : X ⟶ Y) :
    tensorComplexMap (𝟙 _) f ≫ (tensorComplexLeftUnitor.{v} Y).hom =
      (tensorComplexLeftUnitor.{v} X).hom ≫ f := by
  refine (isTensor_tensorMk _ _).hom_ext fun p q n h a x => ?_
  induction p, a using unit_cases with
  | zero p => simp only [map_zero, LinearMap.zero_apply]
  | smul c =>
    obtain rfl : q = n := by lia
    simp only [map_smul, LinearMap.smul_apply, comp_f_apply, tensorComplexMap_tensorMk,
      id_f_apply, tensorComplexLeftUnitor_tensorMk]

private theorem tensorComplexRightUnitor_naturality (f : X ⟶ Y) :
    tensorComplexMap f (𝟙 _) ≫ (tensorComplexRightUnitor.{v} Y).hom =
      (tensorComplexRightUnitor.{v} X).hom ≫ f := by
  refine (isTensor_tensorMk _ _).hom_ext fun p q n h x a => ?_
  induction q, a using unit_cases with
  | zero p => simp only [map_zero]
  | smul c =>
    obtain rfl : p = n := by lia
    simp only [map_smul, comp_f_apply, tensorComplexMap_tensorMk, id_f_apply,
      tensorComplexRightUnitor_tensorMk]

private theorem tensorComplex_pentagon :
    tensorComplexMap (tensorComplexAssoc W X Y).hom (𝟙 Z) ≫
        (tensorComplexAssoc W (tensorComplex X Y) Z).hom ≫
          tensorComplexMap (𝟙 W) (tensorComplexAssoc X Y Z).hom =
      (tensorComplexAssoc (tensorComplex W X) Y Z).hom ≫
        (tensorComplexAssoc W X (tensorComplex Y Z)).hom :=
  tensorComplex_hom_ext₄ fun {p q r s a b n} h h' h'' w x y z => by
    have h1 : p + (q + r) = b := by lia
    have h2 : p + (q + r + s) = n := by lia
    have h3 : q + (r + s) = q + r + s := by lia
    have h4 : a + (r + s) = n := by lia
    simp only [comp_f_apply, tensorComplexMap_tensorMk, id_f_apply,
      tensorComplexAssoc_tensorMk h rfl h' h1, tensorComplexAssoc_tensorMk h1 rfl h'' h2,
      tensorComplexAssoc_tensorMk rfl rfl rfl h3, tensorComplexAssoc_tensorMk h' rfl h'' h4,
      tensorComplexAssoc_tensorMk h h3 h4 h2]

private theorem tensorComplex_triangle :
    (tensorComplexAssoc X (unitComplex.{v} k) Y).hom ≫
        tensorComplexMap (𝟙 X) (tensorComplexLeftUnitor.{v} Y).hom =
      tensorComplexMap (tensorComplexRightUnitor.{v} X).hom (𝟙 Y) :=
  tensorComplex_hom_ext₃ fun {p q r a n} h h' x c y => by
    induction q, c using unit_cases with
    | zero p => simp only [map_zero, LinearMap.zero_apply]
    | smul c =>
      obtain rfl : p = a := by lia
      simp only [map_smul, LinearMap.smul_apply, comp_f_apply, id_f_apply,
        tensorComplexAssoc_tensorMk h (zero_add r) h' h', tensorComplexMap_tensorMk,
        tensorComplexLeftUnitor_tensorMk, tensorComplexRightUnitor_tensorMk]

end Coherence

namespace ModuleComplex

variable (k)

/-- The operations of the monoidal category of chain complexes of modules. -/
@[implicit_reducible]
noncomputable def monoidalCategoryStruct :
    MonoidalCategoryStruct (ChainComplex (ModuleCat.{max u v} k) ℤ) where
  tensorObj := tensorComplex
  whiskerLeft X _ _ f := tensorComplexMap (𝟙 X) f
  whiskerRight f Y := tensorComplexMap f (𝟙 Y)
  tensorHom := tensorComplexMap
  tensorUnit := unitComplex.{v} k
  associator := tensorComplexAssoc
  leftUnitor := tensorComplexLeftUnitor.{v}
  rightUnitor := tensorComplexRightUnitor.{v}

/-- The monoidal category of chain complexes of modules, indexed by the integers. -/
noncomputable scoped instance monoidalCategory :
    MonoidalCategory (ChainComplex (ModuleCat.{max u v} k) ℤ) :=
  letI := monoidalCategoryStruct.{v} k
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => (isTensor_tensorMk _ _).hom_ext fun _ _ _ _ _ _ =>
      tensorComplexMap_tensorMk ..)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := by exact tensorComplexMap_comp.{v})
    (associator_naturality := by exact tensorComplexAssoc_naturality.{v})
    (leftUnitor_naturality := by exact tensorComplexLeftUnitor_naturality.{v})
    (rightUnitor_naturality := by exact tensorComplexRightUnitor_naturality.{v})
    (pentagon := by exact fun _ _ _ _ => tensorComplex_pentagon.{v})
    (triangle := by exact fun _ _ => tensorComplex_triangle.{v})

variable {k} {K L M N P Q : ChainComplex (ModuleCat.{max u v} k) ℤ}

/-- The map `1 ⊗ N ⟶ M ⊗ N ⟶ P` given by `i : 1 ⟶ M` and `m`, precomposed with `N ≅ 1 ⊗ N`. -/
theorem leftUnitor_inv_whiskerRight_comp_apply (i : 𝟙_ (ChainComplex (ModuleCat.{max u v} k) ℤ) ⟶ M)
    (m : M ⊗ N ⟶ P) {p : ℤ} (y : N.X p) :
    ((λ_ N).inv ≫ i ▷ N ≫ m).f p y =
      m.f p (tensorMk M N (zero_add p) (i.f 0 (unitGen.{v} k)) y) := by
  have h : (tensorComplexLeftUnitor.{v} N).inv.f p y =
      tensorMk _ _ (zero_add p) (unitGen.{v} k) y :=
    inv_f_apply _ (tensorComplexLeftUnitor_tensorMk _ y)
  exact congrArg (m.f p) ((congrArg ((tensorComplexMap i (𝟙 N)).f p) h).trans
    (tensorComplexMap_tensorMk (M := unitComplex.{v} k) i (𝟙 N) _ _ y))

/-- The map `M ⊗ 1 ⟶ M ⊗ N ⟶ P` given by `i : 1 ⟶ N` and `m`, precomposed with `M ≅ M ⊗ 1`. -/
theorem rightUnitor_inv_whiskerLeft_comp_apply (i : 𝟙_ (ChainComplex (ModuleCat.{max u v} k) ℤ) ⟶ N)
    (m : M ⊗ N ⟶ P) {p : ℤ} (x : M.X p) :
    ((ρ_ M).inv ≫ M ◁ i ≫ m).f p x =
      m.f p (tensorMk M N (add_zero p) x (i.f 0 (unitGen.{v} k))) := by
  have h : (tensorComplexRightUnitor.{v} M).inv.f p x =
      tensorMk _ _ (add_zero p) x (unitGen.{v} k) :=
    inv_f_apply _ (tensorComplexRightUnitor_tensorMk _ x)
  exact congrArg (m.f p) ((congrArg ((tensorComplexMap (𝟙 M) i).f p) h).trans
    (tensorComplexMap_tensorMk (N := unitComplex.{v} k) (𝟙 M) i _ x _))

/-- The map `K ⊗ (L ⊗ M) ⟶ (K ⊗ L) ⊗ M ⟶ N ⊗ M ⟶ P` on elements. -/
theorem associator_inv_whiskerRight_comp_apply (m : K ⊗ L ⟶ N) (m' : N ⊗ M ⟶ P)
    {p q r a b n : ℤ} (hpq : p + q = a) (hqr : q + r = b) (ha : a + r = n) (hb : p + b = n)
    (x : K.X p) (y : L.X q) (z : M.X r) :
    ((α_ K L M).inv ≫ m ▷ M ≫ m').f n (tensorMk K _ hb x (tensorMk L M hqr y z)) =
      m'.f n (tensorMk N M ha (m.f a (tensorMk K L hpq x y)) z) := by
  have h : (tensorComplexAssoc K L M).inv.f n (tensorMk K _ hb x (tensorMk L M hqr y z)) =
      tensorMk _ M ha (tensorMk K L hpq x y) z :=
    inv_f_apply _ (tensorComplexAssoc_tensorMk hpq hqr ha hb x y z)
  exact congrArg (m'.f n) ((congrArg ((tensorComplexMap m (𝟙 M)).f n) h).trans
    (tensorComplexMap_tensorMk (M := tensorComplex K L) m (𝟙 M) ha _ z))

/-- The map `K ⊗ Q ⟶ K ⊗ N ⟶ P` on elements. -/
theorem whiskerLeft_comp_apply (m : Q ⟶ N) (m' : K ⊗ N ⟶ P) {p a n : ℤ} (h : p + a = n)
    (x : K.X p) (y : Q.X a) :
    (K ◁ m ≫ m').f n (tensorMk K Q h x y) = m'.f n (tensorMk K N h x (m.f a y)) := by
  exact congrArg (m'.f n) (tensorComplexMap_tensorMk (𝟙 K) m h x y)

end ModuleComplex

end HigherAlgebra
