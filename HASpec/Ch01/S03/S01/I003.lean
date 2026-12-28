module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow

@[expose] public section

open CategoryTheory

universe w v u' u

namespace HASpec

/-- Higher Algebra, Remark 1.3.1.3. Let `φ : k →+* k'` be a homomorphism of commutative rings. Let
`C`, `Map'`, `comp'`, `one'` be a differential graded category over `k'`, written as in Definition
1.3.1.1. Thus `comp' h g f` is the composite of `g` and `f`, with a proof `h` that the degrees add
up. Then there is a differential graded category `Map`, `comp`, `one` over `k` with the same
objects, obtained by neglect of structure. This is expressed by additive bijections `e` between
the groups of `Map` and `Map'` in each degree.
* A scalar `a` of `k` acts as `φ a`.
* The differentials, the composites and the identities are the same under `e`.
* The Leibniz rule, the unit laws and associativity hold over `k`.

The rings may lie in different universes. The printed special case is the instance where `k` is
the ring of integers and `φ` is the unique homomorphism to `k'`. -/
def dgRestrictScalars : Prop :=
  ∀ (k : Type u) (k' : Type u') [CommRing k] [CommRing k'] (φ : k →+* k') (C : Type w)
    (Map' : C → C → ChainComplex (ModuleCat.{v} k') ℤ)
    (comp' : ∀ {X Y Z : C} {p q n : ℤ}, p + q = n →
      ((Map' Y Z).X p →ₗ[k'] (Map' X Y).X q →ₗ[k'] (Map' X Z).X n))
    (one' : ∀ X : C, (Map' X X).X 0),
    (∀ (X Y Z : C) (p q n : ℤ) (h : p + q = n) (g : (Map' Y Z).X p) (f : (Map' X Y).X q),
      (Map' X Z).d n (n - 1) (comp' h g f) =
        comp' (by lia : p - 1 + q = n - 1) ((Map' Y Z).d p (p - 1) g) f +
          p.negOnePow • comp' (by lia : p + (q - 1) = n - 1) g ((Map' X Y).d q (q - 1) f)) →
    (∀ (X Y : C) (p : ℤ),
      (∀ g : (Map' X Y).X p, comp' (add_zero p) g (one' X) = g) ∧
      ∀ f : (Map' X Y).X p, comp' (zero_add p) (one' Y) f = f) →
    (∀ (W X Y Z : C) (p q r a b n : ℤ) (hrq : r + q = a) (hqp : q + p = b)
      (ha : a + p = n) (hb : r + b = n)
      (f : (Map' W X).X p) (g : (Map' X Y).X q) (h : (Map' Y Z).X r),
      comp' ha (comp' hrq h g) f = comp' hb h (comp' hqp g f)) →
    ∃ (Map : C → C → ChainComplex (ModuleCat.{v} k) ℤ)
      (comp : ∀ {X Y Z : C} {p q n : ℤ}, p + q = n →
        ((Map Y Z).X p →ₗ[k] (Map X Y).X q →ₗ[k] (Map X Z).X n))
      (one : ∀ X : C, (Map X X).X 0)
      (e : ∀ {X Y : C} {p : ℤ}, (Map X Y).X p ≃+ (Map' X Y).X p),
      (∀ (X Y : C) (p : ℤ) (a : k) (f : (Map X Y).X p), e (a • f) = φ a • e f) ∧
      (∀ (X Y : C) (p : ℤ) (f : (Map X Y).X p),
        e ((Map X Y).d p (p - 1) f) = (Map' X Y).d p (p - 1) (e f)) ∧
      (∀ (X Y Z : C) (p q n : ℤ) (h : p + q = n) (g : (Map Y Z).X p) (f : (Map X Y).X q),
        e (comp h g f) = comp' h (e g) (e f)) ∧
      (∀ X : C, e (one X) = one' X) ∧
      (∀ (X Y Z : C) (p q n : ℤ) (h : p + q = n) (g : (Map Y Z).X p) (f : (Map X Y).X q),
        (Map X Z).d n (n - 1) (comp h g f) =
          comp (by lia : p - 1 + q = n - 1) ((Map Y Z).d p (p - 1) g) f +
            p.negOnePow • comp (by lia : p + (q - 1) = n - 1) g ((Map X Y).d q (q - 1) f)) ∧
      (∀ (X Y : C) (p : ℤ),
        (∀ g : (Map X Y).X p, comp (add_zero p) g (one X) = g) ∧
        ∀ f : (Map X Y).X p, comp (zero_add p) (one Y) f = f) ∧
      ∀ (W X Y Z : C) (p q r a b n : ℤ) (hrq : r + q = a) (hqp : q + p = b)
        (ha : a + p = n) (hb : r + b = n)
        (f : (Map W X).X p) (g : (Map X Y).X q) (h : (Map Y Z).X r),
        comp ha (comp hrq h g) f = comp hb h (comp hqp g f)

end HASpec
