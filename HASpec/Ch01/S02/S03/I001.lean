module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HASpec

/-- Higher Algebra, Definition 1.2.3.1. Let `A` be an additive category. The printed chain
complexes with values in `A` are the objects of Mathlib's `ChainComplex A ℤ`, whose differentials
lower the degree by one.
* A complex amounts to objects `X n` and morphisms `d n : X n ⟶ X (n - 1)` for all integers `n`
  such that `d n` followed by `d (n - 1)` is zero.
* The source leaves the morphisms implicit. They are the families of morphisms, one in each
  degree, which commute with the differentials. They are composed and added degree by degree.
* The category of chain complexes is again additive.
* The complexes with `X k` zero for `k < n` form a full subcategory. Keeping the degrees `n + m`
  with `m` a natural number is an equivalence from it to `ChainComplex A ℕ`. For `n = 0` this
  compares the two usual models of nonnegatively graded chain complexes.
* The complexes with `X k` zero for `k > n` form a full subcategory. Keeping the degrees `n - m`
  is an equivalence from it to `CochainComplex A ℕ`, where the differentials raise `m` by one.

The two equivalences with complexes indexed by the natural numbers are not in the source. They are
added for use in the later items.

Additivity is read as a `Preadditive` structure and finite biproducts. An embedding of complex
shapes is determined by its function `e.f` on degrees. -/
def chainComplexes : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
    Function.Bijective (fun K : ChainComplex A ℤ =>
      (⟨⟨K.X, fun n => K.d n (n - 1)⟩, fun _ => K.d_comp_d _ _ _⟩ :
        {S : Σ X : ℤ → A, ∀ n, X n ⟶ X (n - 1) // ∀ n, S.2 n ≫ S.2 (n - 1) = 0})) ∧
    (∀ K L : ChainComplex A ℤ, Function.Bijective (fun f : K ⟶ L =>
      (⟨f.f, fun _ => f.comm _ _⟩ :
        {g : ∀ n, K.X n ⟶ L.X n // ∀ n, g n ≫ L.d n (n - 1) = K.d n (n - 1) ≫ g (n - 1)}))) ∧
    (∀ (K L M : ChainComplex A ℤ) (f g : K ⟶ L) (h : L ⟶ M) (n : ℤ),
      (f ≫ h).f n = f.f n ≫ h.f n ∧ (f + g).f n = f.f n + g.f n) ∧
    HasFiniteBiproducts (ChainComplex A ℤ) ∧
    ∀ n : ℤ,
      (∃ (e : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℤ)) (_ : e.IsRelIff),
        (∀ m : ℕ, e.f m = n + m) ∧
          (ObjectProperty.ι (fun K : ChainComplex A ℤ => ∀ k < n, IsZero (K.X k)) ⋙
            e.restrictionFunctor A).IsEquivalence) ∧
      ∃ (e : (ComplexShape.up ℕ).Embedding (ComplexShape.down ℤ)) (_ : e.IsRelIff),
        (∀ m : ℕ, e.f m = n - m) ∧
          (ObjectProperty.ι (fun K : ChainComplex A ℤ => ∀ k > n, IsZero (K.X k)) ⋙
            e.restrictionFunctor A).IsEquivalence

end HASpec
