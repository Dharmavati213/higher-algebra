module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow

@[expose] public section

open CategoryTheory

universe w v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.1.5. Let `C`, `Map`, `comp`, `one` be a differential graded category
over a commutative ring `k`, written as in Definition 1.3.1.1. Thus `comp h g f` is the composite
of `g` and `f`, with a proof `h` that the degrees add up. The source takes the integers for `k`.

`Z₀ X Y` is the module of elements `f` of degree `0` with `d f = 0`. These are the morphisms of the
underlying ordinary category in Remark 1.3.1.4. `H₀ X Y` is the cokernel of the differential from
degree `1` to `Z₀ X Y`, and `cls f` is the class of `f`.
* The differential from degree `1` takes values in `Z₀ X Y`.
* Two elements `f`, `g` of `Z₀ X Y` have the same class exactly when `d z = f - g` for some `z` of
  degree `1`.
* `H₀ X Y` is isomorphic to Mathlib's homology of `Map X Y` in degree `0`. The class of `f`
  corresponds to the homology class of the cycle `f`.
* The identities and the composites of elements of `Z₀` lie in `Z₀`. They are called `idZ` and
  `compZ`.
* There is exactly one composition `c` on classes such that the composite of the classes of `g` and
  `f` is the class of the composite of `g` and `f`.
* With this composition there is a category with the same objects `C` and with morphisms `H₀ X Y`.
  The bijections `e` are the identification of the morphisms. The two conditions also say that
  `f ↦ e (cls f)` is a functor from the underlying ordinary category, the identity on objects.

Mathlib writes the composite of `g` and `f` as `f ≫ g`. -/
def dgHomotopyCategory : Prop :=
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
    let Z₀ (X Y : C) : Submodule k ((Map X Y).X 0) := LinearMap.ker ((Map X Y).d 0 (-1)).hom
    let H₀ (X Y : C) : Type v :=
      Z₀ X Y ⧸ (LinearMap.range ((Map X Y).d 1 0).hom).comap (Z₀ X Y).subtype
    let cls {X Y : C} (f : Z₀ X Y) : H₀ X Y := Submodule.Quotient.mk f
    (∀ (X Y : C) (z : (Map X Y).X 1), (Map X Y).d 1 0 z ∈ Z₀ X Y) ∧
    (∀ (X Y : C) (f g : Z₀ X Y),
      cls f = cls g ↔ ∃ z : (Map X Y).X 1, (Map X Y).d 1 0 z = f.1 - g.1) ∧
    (∀ X Y : C, ∃ η : H₀ X Y ≃ₗ[k] (Map X Y).homology 0,
      ∀ (z : (Map X Y).cycles 0) (f : Z₀ X Y),
        (Map X Y).iCycles 0 z = f.1 → η (cls f) = (Map X Y).homologyπ 0 z) ∧
    ∃ (idZ : ∀ X : C, Z₀ X X) (compZ : ∀ {X Y Z : C}, Z₀ Y Z → Z₀ X Y → Z₀ X Z),
      (∀ X : C, (idZ X).1 = one X) ∧
      (∀ (X Y Z : C) (g : Z₀ Y Z) (f : Z₀ X Y), (compZ g f).1 = comp (add_zero 0) g.1 f.1) ∧
      (∃! c : ∀ X Y Z : C, H₀ Y Z → H₀ X Y → H₀ X Z,
        ∀ (X Y Z : C) (g : Z₀ Y Z) (f : Z₀ X Y), c X Y Z (cls g) (cls f) = cls (compZ g f)) ∧
      ∃ (_ : Category.{v} C) (e : ∀ {X Y : C}, H₀ X Y ≃ (X ⟶ Y)),
        (∀ X : C, e (cls (idZ X)) = 𝟙 X) ∧
        ∀ (X Y Z : C) (g : Z₀ Y Z) (f : Z₀ X Y),
          e (cls (compZ g f)) = e (cls f) ≫ e (cls g)

end HASpec
