module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow

@[expose] public section

open CategoryTheory

universe w v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.1.2. Let `C`, `Map`, `comp`, `one` be a differential graded category
over a commutative ring `k`, written as in Definition 1.3.1.1. Thus `comp h g f` is the composite
of `g` and `f`, with a proof `h` that the degrees add up. The assumptions are the Leibniz rule, the
unit laws and associativity. They do not include that identities are cycles.

The conclusion is that the differential of `one X` is zero. The printed computation is included:
this differential is the sum of its composites with `one X` on both sides, hence equal to twice
itself. The source takes the integers for `k`. Here `k` is arbitrary. -/
def dgIdentityCycle : Prop :=
  ∀ (k : Type u) [CommRing k] (C : Type w) (Map : C → C → ChainComplex (ModuleCat.{v} k) ℤ)
    (comp : ∀ {X Y Z : C} {p q n : ℤ}, p + q = n →
      ((Map Y Z).X p →ₗ[k] (Map X Y).X q →ₗ[k] (Map X Z).X n))
    (one : ∀ X : C, (Map X X).X 0),
    (∀ (X Y Z : C) (p q n : ℤ) (h : p + q = n) (g : (Map Y Z).X p) (f : (Map X Y).X q),
      (Map X Z).d n (n - 1) (comp h g f) =
        comp (by lia : p - 1 + q = n - 1) ((Map Y Z).d p (p - 1) g) f +
          p.negOnePow • comp (by lia : p + (q - 1) = n - 1) g ((Map X Y).d q (q - 1) f)) →
    (∀ (X Y : C) (p : ℤ),
      (∀ g : (Map X Y).X p, comp (add_zero p) g (one X) = g) ∧
      ∀ f : (Map X Y).X p, comp (zero_add p) (one Y) f = f) →
    (∀ (W X Y Z : C) (p q r a b n : ℤ) (hrq : r + q = a) (hqp : q + p = b)
      (ha : a + p = n) (hb : r + b = n)
      (f : (Map W X).X p) (g : (Map X Y).X q) (h : (Map Y Z).X r),
      comp ha (comp hrq h g) f = comp hb h (comp hqp g f)) →
    ∀ X : C,
      (Map X X).d 0 (-1) (one X) =
        comp (by lia : (-1 : ℤ) + 0 = -1) ((Map X X).d 0 (-1) (one X)) (one X) +
          comp (by lia : (0 : ℤ) + -1 = -1) (one X) ((Map X X).d 0 (-1) (one X)) ∧
      (Map X X).d 0 (-1) (one X) = (2 : ℤ) • (Map X X).d 0 (-1) (one X) ∧
      (Map X X).d 0 (-1) (one X) = 0

end HASpec
