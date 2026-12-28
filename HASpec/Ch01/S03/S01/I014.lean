module

public import HigherToposTheory.Chapter1.FibrantSimplicialCategories
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

universe w v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.1.14. The underlying simplicial category of a differential graded
category is fibrant, that is, its mapping spaces are Kan complexes. `IsFibrantSimplicialCategory` is
the notion of the HTT library.

Let `C`, `Map`, `comp`, `one` be a differential graded category over a commutative ring `k`,
written as in Definition 1.3.1.1. Thus `comp h g f` is the composite of `g` and `f`, with a proof
`h` that the degrees add up. The source takes the integers for `k`. The underlying simplicial
category is described as in Construction 1.3.1.13, and the claim holds for every simplicial category
with this description.
* `T X Y` is the truncation of `Map X Y` to degrees `≥ 0`, with inclusion `i X Y`. Complexes that
  vanish in negative degrees are replaced by `ChainComplex _ ℕ`.
* `DK` is the Dold–Kan functor, Mathlib's `AlgebraicTopology.DoldKan.Γ₀`, and `U` takes the
  underlying simplicial set. The isomorphisms `θ` identify the mapping spaces with
  `U (DK (T X Y))`.
* `top s` is the projection of an `n`-simplex `s` to the summand of the identity of `[n]`, and
  `chain s` is the corresponding element of degree `n` in `Map X Y`.
* The identity of `X` has the chain `one X` in dimension zero, and the chain zero in positive
  dimensions.
* The chain of a composite of `n`-simplices is given by the Alexander–Whitney formula. It is the
  sum over `0 ≤ p ≤ n` of the composites of the chain of `g` on the vertices `0, …, p` with the
  chain of `f` on the vertices `p, …, n`.

The last two conditions are part of the description of the simplicial category. The conclusion only
depends on the mapping spaces, which are underlying simplicial sets of simplicial abelian groups, as
in Remark 1.2.3.14. -/
def dgUnderlyingSimplicialCategoryFibrant : Prop :=
  let DK : ChainComplex AddCommGrpCat.{v} ℕ ⥤ SimplicialObject AddCommGrpCat.{v} :=
    AlgebraicTopology.DoldKan.Γ₀
  let U : SimplicialObject AddCommGrpCat.{v} ⥤ SSet.{v} :=
    (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})
  let top {T : ChainComplex AddCommGrpCat.{v} ℕ} {n : ℕ} (s : (U.obj (DK.obj T)) _⦋n⦌) : T.X n :=
    (AlgebraicTopology.DoldKan.Γ₀.splitting T).πSummand
      (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) s
  let front {S : SSet.{v}} {n : ℕ} (p : Fin (n + 1)) (s : S _⦋n⦌) : S _⦋p⦌ :=
    S.map (SimplexCategory.subinterval 0 p (by lia)).op s
  let back {S : SSet.{v}} {n : ℕ} (p : Fin (n + 1)) (s : S _⦋n⦌) : S _⦋n - p⦌ :=
    S.map (SimplexCategory.subinterval p (n - p) (by lia)).op s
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
    ∀ (T : C → C → ChainComplex AddCommGrpCat.{v} ℕ)
      (i : ∀ (X Y : C) (n : ℕ), (T X Y).X n →+ (Map X Y).X (n : ℤ)),
      (∀ X Y : C,
        (∀ (n : ℕ) (x : (T X Y).X (n + 1)),
          i X Y n ((T X Y).d (n + 1) n x) = (Map X Y).d (n + 1 : ℕ) n (i X Y (n + 1) x)) ∧
        (∀ n : ℕ, 0 < n → Function.Bijective (i X Y n)) ∧
        Function.Injective (i X Y 0) ∧
        ∀ y : (Map X Y).X (0 : ℕ), (∃ x, i X Y 0 x = y) ↔ (Map X Y).d (0 : ℕ) (-1) y = 0) →
      ∀ (_ : EnrichedCategory SSet.{v} C)
        (θ : ∀ X Y : C, (X ⟶[SSet.{v}] Y) ≅ U.obj (DK.obj (T X Y))),
        let chain {X Y : C} {n : ℕ} (s : (X ⟶[SSet.{v}] Y) _⦋n⦌) : (Map X Y).X (n : ℤ) :=
          i X Y n (top ((θ X Y).hom.app (op ⦋n⦌) s))
        (∀ (X : C) (z : (𝟙_ SSet.{v}) _⦋0⦌), chain ((eId SSet.{v} X).app (op ⦋0⦌) z) = one X) →
        (∀ (X : C) (n : ℕ) (z : (𝟙_ SSet.{v}) _⦋n + 1⦌),
          chain ((eId SSet.{v} X).app (op ⦋n + 1⦌) z) = 0) →
        (∀ (X Y Z : C) (n : ℕ) (f : (X ⟶[SSet.{v}] Y) _⦋n⦌) (g : (Y ⟶[SSet.{v}] Z) _⦋n⦌),
          chain ((eComp SSet.{v} X Y Z).app (op ⦋n⦌) (f, g)) =
            ∑ p : Fin (n + 1), comp (by lia : ((p : ℕ) : ℤ) + (n - p : ℕ) = n)
              (chain (front p g)) (chain (back p f))) →
        HigherToposTheory.IsFibrantSimplicialCategory.{v, w} C

end HASpec
