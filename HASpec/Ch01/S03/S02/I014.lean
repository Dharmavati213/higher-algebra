module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra SSet.modelCategoryQuillen

universe v u

namespace HASpec

/-- Higher Algebra, Corollary 1.3.2.14. Let `A` be an additive category, let `f : M ⟶ M'` be a map
of chain complexes in `A` and let `Q` be a chain complex in `A`. Suppose that for all integers
`p < q` every map `M.X p ⟶ Q.X q` is the composite of `f.f p` with a map `M'.X p ⟶ Q.X q`. Then
composition with `f` induces a Kan fibration from the simplicial mapping space of `M'` and `Q` to
the simplicial mapping space of `M` and `Q`.

Chain complexes are indexed by all integers and their differentials lower the degree by one.
Additivity of `A` is read as a `Preadditive` structure and finite biproducts.

By Construction 1.3.1.13 the simplicial mapping space is built in three steps.
* `IsMap M N C e` says that `C` is the mapping complex of `M` and `N` from Definition 1.3.2.1.
  Here `C` is a chain complex of abelian groups and `e p` identifies `C.X p` with the product over
  `n` of the groups `M.X n ⟶ N.X (n + p)`. The condition is the printed formula for the
  differential. The maps `XIsoOfEq` identify `N.X a` with `N.X b` for `a = b`.
* `IsTrunc C T i` says that `T` is the truncation of `C` to nonnegative degrees, with inclusion
  `i`. The inclusion commutes with the differentials. It is bijective in positive degrees. In
  degree zero it is injective and its image is the kernel of the differential of `C`. Complexes that
  vanish in negative degrees are replaced by `ChainComplex _ ℕ`.
* The mapping space is the underlying simplicial set `U.obj (DK.obj T)`. Here `DK` is the
  Dold–Kan functor, which is Mathlib's `AlgebraicTopology.DoldKan.Γ₀`.

Pairs `C`, `e` and `T`, `i` with these properties exist, and they are unique up to a unique
isomorphism compatible with `e` or `i`. The statement holds for every choice of them.

The map `θ` of mapping complexes is composition with `f` in each component, and `t` is its
restriction to the truncations. The two formulas determine `θ` and `t`. The statement includes that
they are chain maps. The induced map of mapping spaces is `U.map (DK.map t)`. Mathlib's `Fibration`
for simplicial sets is the right lifting property for the horn inclusions
`Λ[n + 1, i] ⟶ Δ[n + 1]` with `0 ≤ i ≤ n + 1`. -/
def mappingSpaceFibration : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
    let IsMap (M N : ChainComplex A ℤ) (C : ChainComplex AddCommGrpCat.{v} ℤ)
        (e : ∀ p : ℤ, C.X p ≃+ (∀ n : ℤ, M.X n ⟶ N.X (n + p))) : Prop :=
      ∀ (p : ℤ) (x : C.X p) (n : ℤ),
        e (p - 1) (C.d p (p - 1) x) n =
          e p x n ≫ N.d (n + p) (n + (p - 1)) -
            p.negOnePow • M.d n (n - 1) ≫ e p x (n - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let IsTrunc (C : ChainComplex AddCommGrpCat.{v} ℤ) (T : ChainComplex AddCommGrpCat.{v} ℕ)
        (i : ∀ n : ℕ, T.X n ⟶ C.X n) : Prop :=
      (∀ (n : ℕ) (x : T.X (n + 1)), i n (T.d (n + 1) n x) = C.d (n + 1 : ℕ) n (i (n + 1) x)) ∧
      (∀ n : ℕ, 0 < n → Function.Bijective (i n)) ∧
      Function.Injective (i 0) ∧
      ∀ y : C.X (0 : ℕ), (∃ x, i 0 x = y) ↔ C.d (0 : ℕ) (-1) y = 0
    let DK : ChainComplex AddCommGrpCat.{v} ℕ ⥤ SimplicialObject AddCommGrpCat.{v} :=
      AlgebraicTopology.DoldKan.Γ₀
    let U : SimplicialObject AddCommGrpCat.{v} ⥤ SSet.{v} :=
      (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})
    ∀ (M M' Q : ChainComplex A ℤ) (f : M ⟶ M'),
      (∀ p q : ℤ, p < q → Function.Surjective fun g : M'.X p ⟶ Q.X q => f.f p ≫ g) →
        ∀ (C C' : ChainComplex AddCommGrpCat.{v} ℤ)
          (e : ∀ p : ℤ, C.X p ≃+ (∀ n : ℤ, M.X n ⟶ Q.X (n + p)))
          (e' : ∀ p : ℤ, C'.X p ≃+ (∀ n : ℤ, M'.X n ⟶ Q.X (n + p)))
          (T T' : ChainComplex AddCommGrpCat.{v} ℕ)
          (i : ∀ n : ℕ, T.X n ⟶ C.X n) (i' : ∀ n : ℕ, T'.X n ⟶ C'.X n),
          IsMap M Q C e → IsMap M' Q C' e' → IsTrunc C T i → IsTrunc C' T' i' →
            ∃ (θ : C' ⟶ C) (t : T' ⟶ T),
              (∀ (p : ℤ) (x : C'.X p) (n : ℤ), e p (θ.f p x) n = f.f n ≫ e' p x n) ∧
              (∀ (n : ℕ) (x : T'.X n), i n (t.f n x) = θ.f n (i' n x)) ∧
              Fibration (U.map (DK.map t))

end HASpec
