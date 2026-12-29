module

public import HigherAlgebra.DGCategory.Basic
public import HigherAlgebra.DGCategory.Monoidal
public import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Differential graded categories as enriched categories

A differential graded category over `k` with objects `C` is the same as a category with objects `C`
enriched in the monoidal category of chain complexes of `k`-modules. Both have the same complexes
of morphisms. The composition of an enriched category in Mathlib is a map
`Hom X Y ⊗ Hom Y Z ⟶ Hom X Z`, and in a differential graded category `comp h g f` has the later
morphism `g` first. The exchange of the two factors gives the sign `(-1) ^ (p * q)` for `g` of
degree `p` and `f` of degree `q`, see `ComplexPairing.swap`.

The ordinary category underlying an enriched category has the cycles of degree `0` as morphisms.

The modules lie in the universe `max u v`, since the unit of the tensor product contains `k`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped HigherAlgebra.ModuleComplex

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k] {C : Type w}

section OfEnriched

variable (E : EnrichedCategory (ChainComplex (ModuleCat.{max u v} k) ℤ) C)

/-- The composition of an enriched category, as a pairing of chain complexes. -/
noncomputable def enrichedPairing (X Y Z : C) :
    ComplexPairing (E.Hom X Y) (E.Hom Y Z) (E.Hom X Z) := fun _ _ _ h =>
  (tensorMk _ _ h).compr₂ ((E.comp X Y Z).f _).hom

/-- The composition of an enriched category satisfies the Leibniz rule. -/
theorem isLeibniz_enrichedPairing (X Y Z : C) : (enrichedPairing.{w, v} E X Y Z).IsLeibniz :=
  ((isTensor_tensorMk _ _).isLeibniz_iff_exists_hom _).2 ⟨E.comp X Y Z, fun _ _ _ _ _ _ => rfl⟩

/-- The differential graded category given by an enriched category. -/
noncomputable def ofEnriched : DGCategory.{w, max u v} k C where
  Map := E.Hom
  comp {X Y Z _ _ _} h := (enrichedPairing.{w, v} E X Y Z).swap h
  one X := (E.id X).f 0 (unitGen.{v} k)
  leibniz {X Y Z _ _ _} h g f := (isLeibniz_enrichedPairing.{w, v} E X Y Z).swap h g f
  comp_one {X Y p} g := by
    rw [ComplexPairing.swap_apply _ _ (zero_add p), mul_zero, Int.negOnePow_zero, one_smul]
    exact (ModuleComplex.leftUnitor_inv_whiskerRight_comp_apply (E.id X) (E.comp X X Y)
      g).symm.trans (congrArg (fun φ : E.Hom X Y ⟶ E.Hom X Y => φ.f p g) (E.id_comp X Y))
  one_comp {X Y p} f := by
    rw [ComplexPairing.swap_apply _ _ (add_zero p), zero_mul, Int.negOnePow_zero, one_smul]
    exact (ModuleComplex.rightUnitor_inv_whiskerLeft_comp_apply (E.id Y) (E.comp X Y Y)
      f).symm.trans (congrArg (fun φ : E.Hom X Y ⟶ E.Hom X Y => φ.f p f) (E.comp_id X Y))
  assoc {W X Y Z p q r a b n} hrq hqp ha hb f g h := by
    have e1 : q + r = a := by lia
    have e2 : p + q = b := by lia
    have e3 : p + a = n := by lia
    have e4 : b + r = n := by lia
    have key : enrichedPairing.{w, v} E W Y Z e4 (enrichedPairing.{w, v} E W X Y e2 f g) h =
        enrichedPairing.{w, v} E W X Z e3 f (enrichedPairing.{w, v} E X Y Z e1 g h) :=
      (ModuleComplex.associator_inv_whiskerRight_comp_apply (E.comp W X Y) (E.comp W Y Z)
        e2 e1 e4 e3 f g h).symm.trans ((congrArg (fun φ : E.Hom W X ⊗ E.Hom X Y ⊗ E.Hom Y Z ⟶
          E.Hom W Z => φ.f n (tensorMk _ _ e3 f (tensorMk _ _ e1 g h))) (E.assoc W X Y Z)).trans
            (ModuleComplex.whiskerLeft_comp_apply (E.comp X Y Z) (E.comp W X Z) e3 f _))
    rw [ComplexPairing.swap_apply _ ha e3, ComplexPairing.swap_apply _ hrq e1,
      ComplexPairing.swap_apply _ hb e4, ComplexPairing.swap_apply _ hqp e2,
      LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, LinearMap.smul_apply, key,
      smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 2
    subst hrq hqp
    ring

/-- The composition of `ofEnriched E` in terms of the composition of `E`. -/
theorem ofEnriched_comp_apply {X Y Z : C} {p q n : ℤ} (h : p + q = n) (h' : q + p = n)
    (g : (E.Hom Y Z).X p) (f : (E.Hom X Y).X q) :
    (ofEnriched.{w, v} E).comp (X := X) (Y := Y) (Z := Z) h g f =
      (p * q).negOnePow • (E.comp X Y Z).f n (tensorMk _ _ h' f g) :=
  rfl

end OfEnriched

section ToEnriched

variable (D : DGCategory.{w, max u v} k C)

/-- The composition of a differential graded category, as a map out of the tensor product. The
factors are exchanged with the sign `(-1) ^ (q * p)`. -/
noncomputable def compHom (X Y Z : C) :
    tensorComplex (D.Map X Y) (D.Map Y Z) ⟶ D.Map X Z :=
  (isTensor_tensorMk _ _).desc
    (ComplexPairing.swap fun _ _ _ h => D.comp (X := X) (Y := Y) (Z := Z) h)
    (ComplexPairing.IsLeibniz.swap fun _ _ _ h g f => D.leibniz h g f)

/-- The composition of a differential graded category on elements of the tensor product. -/
theorem compHom_tensorMk {X Y Z : C} {p q n : ℤ} (h : q + p = n) (h' : p + q = n)
    (f : (D.Map X Y).X q) (g : (D.Map Y Z).X p) :
    (D.compHom.{w, v} X Y Z).f n (tensorMk _ _ h f g) = (q * p).negOnePow • D.comp h' g f :=
  (isTensor_tensorMk _ _).desc_apply ..

/-- Associativity of the composition, for maps out of the tensor product. -/
private theorem compHom_assoc {W X Y Z : C} {p q r a b n : ℤ} (hpq : p + q = b) (hqr : q + r = a)
    (ha : p + a = n) (hb : b + r = n) (f : (D.Map W X).X p) (g : (D.Map X Y).X q)
    (h : (D.Map Y Z).X r) :
    (D.compHom.{w, v} W Y Z).f n
        (tensorMk _ _ hb ((D.compHom.{w, v} W X Y).f b (tensorMk _ _ hpq f g)) h) =
      (D.compHom.{w, v} W X Z).f n
        (tensorMk _ _ ha f ((D.compHom.{w, v} X Y Z).f a (tensorMk _ _ hqr g h))) := by
  rw [compHom_tensorMk _ hb (by lia : r + b = n), compHom_tensorMk _ hpq (by lia : q + p = b),
    compHom_tensorMk _ ha (by lia : a + p = n), compHom_tensorMk _ hqr (by lia : r + q = a),
    LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
    D.assoc _ (by lia : q + p = b) _ (by lia), smul_smul, smul_smul, ← Int.negOnePow_add,
    ← Int.negOnePow_add]
  congr 2
  subst hpq hqr
  ring

/-- The identity of an object, as a map from the unit complex. -/
noncomputable def oneHom (X : C) :
    𝟙_ (ChainComplex (ModuleCat.{max u v} k) ℤ) ⟶ D.Map X X :=
  ((d_eq_zero_iff_exists_unitComplex_hom.{v} _).1 (D.d_one X)).choose

/-- The map from the unit complex sends the generator to the identity. -/
theorem oneHom_unitGen (X : C) : (D.oneHom.{w, v} X).f 0 (unitGen.{v} k) = D.one X :=
  ((d_eq_zero_iff_exists_unitComplex_hom.{v} _).1 (D.d_one X)).choose_spec

private theorem oneHom_compHom {X Y : C} {p : ℤ} (f : (D.Map X Y).X p) :
    (D.compHom.{w, v} X X Y).f p
      (tensorMk _ _ (zero_add p) ((D.oneHom.{w, v} X).f 0 (unitGen.{v} k)) f) = f := by
  rw [oneHom_unitGen, compHom_tensorMk _ _ (add_zero p), zero_mul, Int.negOnePow_zero, one_smul,
    D.comp_one]

private theorem compHom_oneHom {X Y : C} {p : ℤ} (f : (D.Map X Y).X p) :
    (D.compHom.{w, v} X Y Y).f p
      (tensorMk _ _ (add_zero p) f ((D.oneHom.{w, v} Y).f 0 (unitGen.{v} k))) = f := by
  rw [oneHom_unitGen, compHom_tensorMk _ _ (zero_add p), mul_zero, Int.negOnePow_zero, one_smul,
    D.one_comp]

/-- The enriched category given by a differential graded category. -/
@[implicit_reducible]
noncomputable def toEnriched : EnrichedCategory (ChainComplex (ModuleCat.{max u v} k) ℤ) C where
  Hom := D.Map
  id := D.oneHom.{w, v}
  comp := D.compHom.{w, v}
  id_comp X Y := by
    exact ComplexPairing.complexHom_ext fun p f =>
      (ModuleComplex.leftUnitor_inv_whiskerRight_comp_apply _ _ f).trans (D.oneHom_compHom f)
  comp_id X Y := by
    exact ComplexPairing.complexHom_ext fun p f =>
      (ModuleComplex.rightUnitor_inv_whiskerLeft_comp_apply _ _ f).trans (D.compHom_oneHom f)
  assoc W X Y Z := by
    exact tensorComplex_hom_ext₃' fun h h' f g i =>
      (ModuleComplex.associator_inv_whiskerRight_comp_apply _ _ rfl h (by lia) h' f g i).trans
        ((D.compHom_assoc.{w, v} rfl h h' _ f g i).trans
          (ModuleComplex.whiskerLeft_comp_apply _ _ h' f _).symm)

end ToEnriched

/-- Enriched categories with the same complexes, identities and compositions are equal. -/
private theorem enriched_congr {Hom : C → C → ChainComplex (ModuleCat.{max u v} k) ℤ}
    {i i' : ∀ X, 𝟙_ (ChainComplex (ModuleCat.{max u v} k) ℤ) ⟶ Hom X X}
    {c c' : ∀ X Y Z, Hom X Y ⊗ Hom Y Z ⟶ Hom X Z} (hi : i = i') (hc : c = c')
    {h₁ h₂ h₃ h₁' h₂' h₃'} :
    (⟨Hom, i, c, h₁, h₂, h₃⟩ : EnrichedCategory _ C) = ⟨Hom, i', c', h₁', h₂', h₃'⟩ := by
  subst hi hc
  rfl

/-- Differential graded categories with the same complexes, compositions and identities are
equal. -/
private theorem mk_congr {Map : C → C → ChainComplex (ModuleCat.{v} k) ℤ}
    {c c' : ∀ {X Y Z : C}, ComplexPairing (Map Y Z) (Map X Y) (Map X Z)}
    {i i' : ∀ X, (Map X X).X 0} (hc : ∀ X Y Z, @c X Y Z = @c' X Y Z) (hi : i = i')
    {h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'} :
    (⟨Map, fun h => c h, i, h₁, h₂, h₃, h₄⟩ : DGCategory k C) =
      ⟨Map, fun h => c' h, i', h₁', h₂', h₃', h₄'⟩ := by
  obtain rfl : @c = @c' := funext fun X => funext fun Y => funext fun Z => hc X Y Z
  subst hi
  rfl

/-- Differential graded categories with objects `C` are the same as categories with objects `C`
enriched in chain complexes of modules. -/
noncomputable def enrichedEquiv :
    EnrichedCategory (ChainComplex (ModuleCat.{max u v} k) ℤ) C ≃ DGCategory.{w, max u v} k C where
  toFun := ofEnriched.{w, v}
  invFun := toEnriched.{w, v}
  left_inv E := by
    exact enriched_congr
      (funext fun X => unitComplex_hom_ext.{v} (oneHom_unitGen.{w, v} _ X))
      (funext fun X => funext fun Y => funext fun Z =>
        (isTensor_tensorMk _ _).hom_ext fun q p n h f g =>
          ((isTensor_tensorMk _ _).desc_apply _ _ h f g).trans
            (congrArg (fun b : ComplexPairing _ _ _ => b h f g)
              (ComplexPairing.swap_swap (enrichedPairing.{w, v} E X Y Z))))
  right_inv D := by
    exact mk_congr
      (fun X Y Z => by
        have h : enrichedPairing.{w, v} D.toEnriched X Y Z =
            ComplexPairing.swap fun _ _ _ h => D.comp (X := X) (Y := Y) (Z := Z) h := by
          funext q p n h
          ext f g
          exact D.compHom_tensorMk.{w, v} h (by lia) f g
        exact (congrArg ComplexPairing.swap h).trans (ComplexPairing.swap_swap _))
      (funext fun X => oneHom_unitGen.{w, v} D X)

/-- Every differential graded category comes from exactly one enriched category. -/
theorem bijective_ofEnriched : Function.Bijective (ofEnriched.{w, v} (k := k) (C := C)) :=
  enrichedEquiv.bijective

section Forget

variable (E : EnrichedCategory (ChainComplex (ModuleCat.{max u v} k) ℤ) C)
  {X Y Z : ForgetEnrichment (ChainComplex (ModuleCat.{max u v} k) ℤ) C}

/-- The element of degree `0` given by a morphism of the underlying ordinary category. -/
noncomputable def homElement (f : X ⟶ Y) : ((ofEnriched.{w, v} E).Map X Y).X 0 :=
  (ForgetEnrichment.homTo _ f).f 0 (unitGen.{v} k)

/-- A morphism of the underlying ordinary category is determined by its element. -/
theorem homElement_injective : Function.Injective (homElement.{w, v} E (X := X) (Y := Y)) :=
  fun _ _ h => unitComplex_hom_ext.{v} h

/-- The elements of degree `0` given by morphisms of the underlying ordinary category are the
cycles. -/
theorem d_eq_zero_iff_exists_homElement (a : ((ofEnriched.{w, v} E).Map X Y).X 0) :
    ((ofEnriched.{w, v} E).Map X Y).d 0 (-1) a = 0 ↔
      ∃ f : X ⟶ Y, homElement.{w, v} E f = a :=
  d_eq_zero_iff_exists_unitComplex_hom.{v} a

/-- The identities of the underlying ordinary category are those of the differential graded
category. -/
theorem homElement_id : homElement.{w, v} E (𝟙 X) = (ofEnriched.{w, v} E).one X :=
  congrArg (fun φ : 𝟙_ _ ⟶ E.Hom X X => φ.f 0 (unitGen.{v} k)) (ForgetEnrichment.homTo_id _ X)

/-- The composites of the underlying ordinary category are those of the differential graded
category. -/
theorem homElement_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    homElement.{w, v} E (f ≫ g) = (ofEnriched.{w, v} E).comp (add_zero 0)
      (homElement.{w, v} E g) (homElement.{w, v} E f) := by
  refine Eq.trans ?_ (ofEnriched_comp_apply.{w, v} E (add_zero 0) (add_zero 0) _ _).symm
  rw [mul_zero, Int.negOnePow_zero, one_smul]
  refine (congrArg (fun φ : 𝟙_ _ ⟶ E.Hom X Z => φ.f 0 (unitGen.{v} k))
    ((ForgetEnrichment.homTo_comp _ f g).trans ?_)).trans
      ((ModuleComplex.leftUnitor_inv_whiskerRight_comp_apply (ForgetEnrichment.homTo _ f)
        (E.Hom X Y ◁ ForgetEnrichment.homTo _ g ≫ E.comp X Y Z) (unitGen.{v} k)).trans
          (ModuleComplex.whiskerLeft_comp_apply _ _ (add_zero 0) _ _))
  rw [tensorHom_def]
  simp only [Category.assoc]
  rfl

end Forget

end HigherAlgebra.DGCategory
