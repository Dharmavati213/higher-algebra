module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Ring.NegOnePow

/-!
# Differential graded categories

A differential graded category over a commutative ring `k` with a given type `C` of objects has a
chain complex of `k`-modules `Map X Y` for any two objects, an associative and unital bilinear
composition with the Leibniz rule, and identities in degree `0`. The complexes are indexed by the
integers and the differentials lower the degree.

The composite of `g` of degree `p` and `f` of degree `q` is written `comp h g f`, in the usual
order of functions. Its degree is any integer `n` with a proof `h` of `p + q = n`.

We prove that the identities are cycles, and we construct the restriction of scalars along a ring
homomorphism.
-/

@[expose] public section

open CategoryTheory

universe w v u' u

namespace HigherAlgebra

/-- A differential graded category over `k` with objects `C`. -/
structure DGCategory (k : Type u) [CommRing k] (C : Type w) where
  /-- The chain complex of morphisms. -/
  Map : C → C → ChainComplex (ModuleCat.{v} k) ℤ
  /-- The composite of `g` and `f`, with a proof that the degrees add up. -/
  comp : ∀ {X Y Z : C} {p q n : ℤ}, p + q = n →
    ((Map Y Z).X p →ₗ[k] (Map X Y).X q →ₗ[k] (Map X Z).X n)
  /-- The identity of an object. -/
  one : ∀ X : C, (Map X X).X 0
  /-- The Leibniz rule. -/
  leibniz : ∀ {X Y Z : C} {p q n : ℤ} (h : p + q = n) (g : (Map Y Z).X p) (f : (Map X Y).X q),
    (Map X Z).d n (n - 1) (comp h g f) =
      comp (by lia : p - 1 + q = n - 1) ((Map Y Z).d p (p - 1) g) f +
        p.negOnePow • comp (by lia : p + (q - 1) = n - 1) g ((Map X Y).d q (q - 1) f)
  /-- The identity is a right unit. -/
  comp_one : ∀ {X Y : C} {p : ℤ} (g : (Map X Y).X p), comp (add_zero p) g (one X) = g
  /-- The identity is a left unit. -/
  one_comp : ∀ {X Y : C} {p : ℤ} (f : (Map X Y).X p), comp (zero_add p) (one Y) f = f
  /-- The composition is associative. -/
  assoc : ∀ {W X Y Z : C} {p q r a b n : ℤ} (hrq : r + q = a) (hqp : q + p = b)
    (ha : a + p = n) (hb : r + b = n)
    (f : (Map W X).X p) (g : (Map X Y).X q) (h : (Map Y Z).X r),
    comp ha (comp hrq h g) f = comp hb h (comp hqp g f)

namespace DGCategory

variable {k : Type u} [CommRing k] {C : Type w} (D : DGCategory.{w, v} k C)

/-- The Leibniz rule for the composite of an identity with itself. -/
theorem d_one_eq_add (X : C) :
    (D.Map X X).d 0 (-1) (D.one X) =
      D.comp (by lia : (-1 : ℤ) + 0 = -1) ((D.Map X X).d 0 (-1) (D.one X)) (D.one X) +
        D.comp (by lia : (0 : ℤ) + -1 = -1) (D.one X) ((D.Map X X).d 0 (-1) (D.one X)) := by
  have h := D.leibniz (add_zero 0) (D.one X) (D.one X)
  rwa [D.comp_one, Int.negOnePow_zero, one_smul] at h

/-- Identities are cycles. This follows from the Leibniz rule and the unit laws. -/
theorem d_one (X : C) : (D.Map X X).d 0 (-1) (D.one X) = 0 := by
  have h := D.d_one_eq_add X
  rwa [D.comp_one, D.one_comp, left_eq_add] at h

section RestrictScalars

variable {k' : Type u'} [CommRing k'] (φ : k →+* k') (D : DGCategory.{w, v} k' C)

/-- The differential graded category over `k` obtained from one over `k'` by restriction of
scalars along `φ : k →+* k'`. The groups, differentials, composites and identities do not change,
see `restrictScalarsEquiv`. -/
noncomputable def restrictScalars : DGCategory.{w, v} k C where
  Map X Y := ((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj (D.Map X Y)
  comp {X Y Z p q n} h :=
    let e {X Y : C} {p : ℤ} : (((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj
      (D.Map X Y)).X p ≃+ (D.Map X Y).X p := AddEquiv.refl _
    LinearMap.mk₂ k (fun g f => e.symm (D.comp h (e g) (e f)))
      (fun g g' f => by simp only [map_add, LinearMap.add_apply])
      (fun a g f => LinearMap.map_smul₂ (D.comp h) (φ a) (e g) (e f))
      (fun g f f' => by simp only [map_add])
      (fun a g f => map_smul (D.comp h (e g)) (φ a) (e f))
  one := D.one
  leibniz := D.leibniz
  comp_one := D.comp_one
  one_comp := D.one_comp
  assoc := D.assoc

/-- The identification of the groups of morphisms before and after restriction of scalars. -/
noncomputable def restrictScalarsEquiv (X Y : C) (p : ℤ) :
    ((D.restrictScalars φ).Map X Y).X p ≃+ (D.Map X Y).X p :=
  AddEquiv.refl _

/-- A scalar `a` acts after restriction of scalars as `φ a` acts before. -/
theorem restrictScalarsEquiv_smul {X Y : C} {p : ℤ} (a : k)
    (f : ((D.restrictScalars φ).Map X Y).X p) :
    D.restrictScalarsEquiv φ X Y p (a • f) = φ a • D.restrictScalarsEquiv φ X Y p f :=
  rfl

/-- Restriction of scalars does not change the differentials. -/
theorem restrictScalarsEquiv_d {X Y : C} (p q : ℤ) (f : ((D.restrictScalars φ).Map X Y).X p) :
    D.restrictScalarsEquiv φ X Y q (((D.restrictScalars φ).Map X Y).d p q f) =
      (D.Map X Y).d p q (D.restrictScalarsEquiv φ X Y p f) :=
  rfl

/-- Restriction of scalars does not change the composites. -/
theorem restrictScalarsEquiv_comp {X Y Z : C} {p q n : ℤ} (h : p + q = n)
    (g : ((D.restrictScalars φ).Map Y Z).X p) (f : ((D.restrictScalars φ).Map X Y).X q) :
    D.restrictScalarsEquiv φ X Z n ((D.restrictScalars φ).comp h g f) =
      D.comp h (D.restrictScalarsEquiv φ Y Z p g) (D.restrictScalarsEquiv φ X Y q f) :=
  rfl

/-- Restriction of scalars does not change the identities. -/
theorem restrictScalarsEquiv_one (X : C) :
    D.restrictScalarsEquiv φ X X 0 ((D.restrictScalars φ).one X) = D.one X :=
  rfl

end RestrictScalars

end DGCategory

end HigherAlgebra
