module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped DirectSum TensorProduct

universe w v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.1.4. Let `k` be a commutative ring. The chain complexes of
`k`-modules are the objects of `ChainComplex (ModuleCat k) ℤ`. The statement says that this
category has a monoidal structure with the following properties, and compares differential graded
categories with Mathlib's `EnrichedCategory` for it. The element `t h x y` stands for `x ⊗ y`.
* `M ⊗ N` is the tensor product complex of Definition 1.3.1.1. In degree `n` it is the direct sum
  of the modules `M.X p ⊗[k] N.X q` with `p + q = n`, and `t` satisfies the Leibniz rule.
* The unit is `k` in degree `0`, with generator `u₀`, and zero in the other degrees.
* Tensor products of chain maps, the associator and the unitors have the usual values on the
  elements `t h x y`, without signs. So these properties determine all the structure.

Let `C` be a type of objects. `Data` consists of the complexes `Map X Y`, the compositions `comp`
and the identities `one`, and `IsDG` is the list of conditions of Definition 1.3.1.1. There
`comp X Y Z h g f` is the composite of `g` and `f`, with a proof `h` that the degrees add up.
* The function `data` is a bijection from the enriched categories with objects `C` to the
  differential graded categories with objects `C`. It keeps the complexes `Map X Y`. Mathlib's
  composition starts from `Map X Y ⊗ Map Y Z`, the source uses the other order. The exchange of the
  two factors brings in the usual sign `(-1) ^ (p * q)`.
* The ordinary category underlying an enriched category is Mathlib's `ForgetEnrichment`. Its
  morphisms are the chain maps from the unit to `Map X Y`. The value `deg₀ f` at `u₀` identifies
  them with the elements `a` of degree `0` with `d a = 0`. Identities and composites are those of
  the differential graded category.

The source compares categories only, and has not defined functors between them at this point. The
modules live in `max u v` because the unit complex contains `k`. -/
def dgEnriched : Prop :=
  ∀ (k : Type u) [CommRing k],
    let Bilin (M N P : ChainComplex (ModuleCat.{max u v} k) ℤ) : Type (max u v) :=
      ∀ ⦃p q n : ℤ⦄, p + q = n → (M.X p →ₗ[k] N.X q →ₗ[k] P.X n)
    let Leibniz {M N P : ChainComplex (ModuleCat.{max u v} k) ℤ} (b : Bilin M N P) : Prop :=
      ∀ ⦃p q n : ℤ⦄ (h : p + q = n) (x : M.X p) (y : N.X q),
        P.d n (n - 1) (b h x y) =
          b (by lia : p - 1 + q = n - 1) (M.d p (p - 1) x) y +
            p.negOnePow • b (by lia : p + (q - 1) = n - 1) x (N.d q (q - 1) y)
    ∃ (_ : MonoidalCategory (ChainComplex (ModuleCat.{max u v} k) ℤ))
      (t : ∀ {M N : ChainComplex (ModuleCat.{max u v} k) ℤ}, Bilin M N (M ⊗ N))
      (u₀ : (𝟙_ (ChainComplex (ModuleCat.{max u v} k) ℤ)).X 0),
      (∀ M N : ChainComplex (ModuleCat.{max u v} k) ℤ, Leibniz (t (M := M) (N := N)) ∧
        ∀ n : ℤ, Function.Bijective
          (DirectSum.toModule k {i : ℤ × ℤ // i.1 + i.2 = n} ((M ⊗ N).X n)
            (fun i => TensorProduct.lift (t i.2)) :
            (⨁ i : {i : ℤ × ℤ // i.1 + i.2 = n}, M.X i.1.1 ⊗[k] N.X i.1.2) → (M ⊗ N).X n)) ∧
      (Function.Bijective (fun a : k => a • u₀) ∧
        ∀ n : ℤ, n ≠ 0 →
          Subsingleton ((𝟙_ (ChainComplex (ModuleCat.{max u v} k) ℤ)).X n)) ∧
      (∀ (M M' N N' : ChainComplex (ModuleCat.{max u v} k) ℤ) (φ : M ⟶ M') (ψ : N ⟶ N')
        (p q n : ℤ) (h : p + q = n) (x : M.X p) (y : N.X q),
        (φ ⊗ₘ ψ).f n (t h x y) = t h (φ.f p x) (ψ.f q y)) ∧
      (∀ (M N P : ChainComplex (ModuleCat.{max u v} k) ℤ) (p q r a b n : ℤ) (hpq : p + q = a)
        (hqr : q + r = b) (ha : a + r = n) (hb : p + b = n) (x : M.X p) (y : N.X q) (z : P.X r),
        (α_ M N P).hom.f n (t ha (t hpq x y) z) = t hb x (t hqr y z)) ∧
      (∀ (M : ChainComplex (ModuleCat.{max u v} k) ℤ) (p : ℤ) (x : M.X p),
        (λ_ M).hom.f p (t (zero_add p) u₀ x) = x ∧ (ρ_ M).hom.f p (t (add_zero p) x u₀) = x) ∧
      ∀ C : Type w,
        let Data : Type (max w (u + 1) (v + 1)) :=
          Σ Map : C → C → ChainComplex (ModuleCat.{max u v} k) ℤ,
            (∀ X Y Z : C, Bilin (Map Y Z) (Map X Y) (Map X Z)) × (∀ X : C, (Map X X).X 0)
        let IsDG : Data → Prop := fun ⟨Map, comp, one⟩ =>
          (∀ X Y Z : C, Leibniz (comp X Y Z)) ∧
          (∀ (X Y : C) (p : ℤ),
            (∀ g : (Map X Y).X p, comp X X Y (add_zero p) g (one X) = g) ∧
            ∀ f : (Map X Y).X p, comp X Y Y (zero_add p) (one Y) f = f) ∧
          ∀ (W X Y Z : C) (p q r a b n : ℤ) (hrq : r + q = a) (hqp : q + p = b)
            (ha : a + p = n) (hb : r + b = n)
            (f : (Map W X).X p) (g : (Map X Y).X q) (h : (Map Y Z).X r),
            comp W X Z ha (comp X Y Z hrq h g) f = comp W Y Z hb h (comp W X Y hqp g f)
        let data (E : EnrichedCategory (ChainComplex (ModuleCat.{max u v} k) ℤ) C) : Data :=
          ⟨E.Hom, fun X Y Z p q _ h => (p * q).negOnePow •
              ((t ((add_comm q p).trans h)).compr₂ ((E.comp X Y Z).f _).hom).flip,
            fun X => (E.id X).f 0 u₀⟩
        (Function.Injective data ∧ ∀ S : Data, IsDG S ↔ ∃ E, data E = S) ∧
        ∀ (E : EnrichedCategory (ChainComplex (ModuleCat.{max u v} k) ℤ) C),
          let deg₀ {X Y : ForgetEnrichment (ChainComplex (ModuleCat.{max u v} k) ℤ) C}
              (f : X ⟶ Y) : ((data E).1 X Y).X 0 := (ForgetEnrichment.homTo _ f).f 0 u₀
          (∀ X Y : ForgetEnrichment (ChainComplex (ModuleCat.{max u v} k) ℤ) C,
            Function.Injective (fun f : X ⟶ Y => deg₀ f) ∧
            ∀ a : ((data E).1 X Y).X 0,
              ((data E).1 X Y).d 0 (-1) a = 0 ↔ ∃ f : X ⟶ Y, deg₀ f = a) ∧
          (∀ X : ForgetEnrichment (ChainComplex (ModuleCat.{max u v} k) ℤ) C,
            deg₀ (𝟙 X) = (data E).2.2 X) ∧
          ∀ (X Y Z : ForgetEnrichment (ChainComplex (ModuleCat.{max u v} k) ℤ) C)
            (f : X ⟶ Y) (g : Y ⟶ Z),
            deg₀ (f ≫ g) = (data E).2.1 X Y Z (add_zero 0) (deg₀ g) (deg₀ f)

end HASpec
