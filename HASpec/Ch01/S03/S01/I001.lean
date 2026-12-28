module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section

open CategoryTheory
open scoped DirectSum TensorProduct

universe w v u

namespace HASpec

/-- Higher Algebra, Definition 1.3.1.1. Let `k` be a commutative ring. A differential graded
category over `k` with objects `C` is given by chain complexes of `k`-modules `Map X Y`, objects of
`ChainComplex (ModuleCat k) ℤ`, by `k`-bilinear maps `comp` and by elements `one X` of degree `0`.
In the notation of the source `comp h g f` is the composite of `g` and `f`, with `g` of degree `p`
and `f` of degree `q`. Its degree is written as any `n` with a proof `h` of `p + q = n`. For
`n = p + q` this is the printed map. The other choices compare degrees such as `p + q + r` and
`p + (q + r)`. The conditions are the Leibniz rule, the two unit laws and associativity. For the
ring of integers `k` is left out of the name.

The statement compares these conditions with the tensor product and with ordinary categories.
* Two complexes `M` and `N` have a tensor product complex `T`. In degree `n` it is the direct sum
  of the modules `M.X p ⊗[k] N.X q` with `p + q = n`, and its differential is given by the Leibniz
  rule on the elements `t h x y`, which stand for `x ⊗ y`.
* For all `X`, `Y`, `Z` the Leibniz rule holds for `comp` exactly when `comp` comes from a chain
  map from the tensor product of `Map Y Z` and `Map X Y` to `Map X Z`. Such a chain
  map is unique. This is the printed identification of the two forms of the composition.
* The unit laws and associativity hold exactly when `comp` and `one` define a `k`-linear category
  with objects `C` and with the direct sum of the modules `(Map X Y).X p` as morphisms.

The last clause is not in the source. It is a check on the remaining conditions. Mathlib writes
the composite of `g` and `f` as `f ≫ g`. -/
def dgCategory : Prop :=
  ∀ (k : Type u) [CommRing k],
    let Bilin (M N P : ChainComplex (ModuleCat.{v} k) ℤ) : Type v :=
      ∀ ⦃p q n : ℤ⦄, p + q = n → (M.X p →ₗ[k] N.X q →ₗ[k] P.X n)
    let Leibniz {M N P : ChainComplex (ModuleCat.{v} k) ℤ} (b : Bilin M N P) : Prop :=
      ∀ ⦃p q n : ℤ⦄ (h : p + q = n) (x : M.X p) (y : N.X q),
        P.d n (n - 1) (b h x y) =
          b (by lia : p - 1 + q = n - 1) (M.d p (p - 1) x) y +
            p.negOnePow • b (by lia : p + (q - 1) = n - 1) x (N.d q (q - 1) y)
    let IsTensor {M N T : ChainComplex (ModuleCat.{v} k) ℤ} (t : Bilin M N T) : Prop :=
      Leibniz t ∧ ∀ n : ℤ, Function.Bijective
        (DirectSum.toModule k {i : ℤ × ℤ // i.1 + i.2 = n} (T.X n)
          (fun i => TensorProduct.lift (t i.2)) :
          (⨁ i : {i : ℤ × ℤ // i.1 + i.2 = n}, M.X i.1.1 ⊗[k] N.X i.1.2) → T.X n)
    (∀ M N : ChainComplex (ModuleCat.{v} k) ℤ,
      ∃ (T : ChainComplex (ModuleCat.{v} k) ℤ) (t : Bilin M N T), IsTensor t) ∧
    ∀ (C : Type w) (Map : C → C → ChainComplex (ModuleCat.{v} k) ℤ)
      (comp : ∀ {X Y Z : C}, Bilin (Map Y Z) (Map X Y) (Map X Z)) (one : ∀ X : C, (Map X X).X 0),
      (∀ (X Y Z : C) (T : ChainComplex (ModuleCat.{v} k) ℤ) (t : Bilin (Map Y Z) (Map X Y) T),
        IsTensor t →
          (Leibniz (comp (X := X) (Y := Y) (Z := Z)) ↔
            ∃ m : T ⟶ Map X Z, ∀ ⦃p q n : ℤ⦄ (h : p + q = n) (g : (Map Y Z).X p)
              (f : (Map X Y).X q), m.f n (t h g f) = comp h g f) ∧
          ∀ m m' : T ⟶ Map X Z, (∀ ⦃p q n : ℤ⦄ (h : p + q = n) (g : (Map Y Z).X p)
              (f : (Map X Y).X q), m.f n (t h g f) = m'.f n (t h g f)) → m = m') ∧
      (((∀ (X Y : C) (p : ℤ),
            (∀ g : (Map X Y).X p, comp (add_zero p) g (one X) = g) ∧
            ∀ f : (Map X Y).X p, comp (zero_add p) (one Y) f = f) ∧
          ∀ (W X Y Z : C) (p q r a b n : ℤ) (hrq : r + q = a) (hqp : q + p = b)
            (ha : a + p = n) (hb : r + b = n)
            (f : (Map W X).X p) (g : (Map X Y).X q) (h : (Map Y Z).X r),
            comp ha (comp hrq h g) f = comp hb h (comp hqp g f)) ↔
        ∃ (_ : Category.{v} C) (_ : Preadditive C) (_ : Linear k C)
          (e : ∀ X Y : C, (X ⟶ Y) ≃ₗ[k] ⨁ p : ℤ, (Map X Y).X p),
          (∀ X : C, e X X (𝟙 X) = DirectSum.lof k ℤ (fun p => (Map X X).X p) 0 (one X)) ∧
          ∀ (X Y Z : C) (p q n : ℤ) (h : p + q = n) (g : (Map Y Z).X p) (f : (Map X Y).X q),
            e X Z ((e X Y).symm (DirectSum.lof k ℤ (fun p => (Map X Y).X p) q f) ≫
                (e Y Z).symm (DirectSum.lof k ℤ (fun p => (Map Y Z).X p) p g)) =
              DirectSum.lof k ℤ (fun p => (Map X Z).X p) n (comp h g f))

end HASpec
