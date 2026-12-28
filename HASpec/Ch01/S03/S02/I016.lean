module

public import HigherToposTheory.Chapter1.HomotopyPullback
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra HigherToposTheory

universe v u

namespace HASpec

/-- Higher Algebra, Corollary 1.3.2.16. A pushout square of chain complexes in an additive category
`A` with a degreewise split map `f` is a homotopy pushout square in the simplicial category of chain
complexes.

Chain complexes are indexed by all integers and their differentials lower the degree by one.
Additivity of `A` is read as a `Preadditive` structure and finite biproducts.
The square has the maps `f : M ⟶ M'`, `g : M ⟶ N`, `g' : M' ⟶ N'` and `f' : N ⟶ N'`. Degreewise
split means that each `f.f p : M.X p ⟶ M'.X p` has a left inverse. No compatibility of these left
inverses with the differentials is asked.

A homotopy pushout in a simplicial category whose mapping spaces are Kan complexes is a square such
that for every object `Q` the square of the mapping spaces to `Q` is a homotopy pullback. The proof
in the source uses the same reading. The mapping spaces are those of Construction 1.3.1.13.
* `Map M N p` is the product over all integers `k` of the groups `M.X k ⟶ N.X (k + p)`, and `d` is
  the printed differential, `d` after `f` minus `(-1) ^ p` times `f` after `d`. This is Definition
  1.3.2.1. The maps `XIsoOfEq` identify `N.X a` with `N.X b` for `a = b`.
* `IsTrunc T i` says that `T` is the truncation of the mapping complex to nonnegative degrees, with
  inclusion `i`. The inclusion commutes with the differentials. It is bijective in positive degrees.
  In degree zero it is injective and its image is the kernel of `d`. Complexes that vanish in
  negative degrees are replaced by `ChainComplex _ ℕ`.
* The mapping space from `K` to `Q` is `U.obj (DK.obj (T K))`. Here `DK` is the Dold–Kan functor,
  which is Mathlib's `AlgebraicTopology.DoldKan.Γ₀`, and `U` takes the underlying simplicial set.

Such `T`, `i` exist, and they are unique up to a unique isomorphism compatible with `i`. The
statement holds for every choice. For a map `w : K ⟶ L` the map `t w` is composition with `w` in
each component. The formula determines `t w`. The statement includes that `t w` is a chain map and
that the square of mapping spaces commutes.

`IsHomotopyPullback` is the library notion of HTT Remark A.2.4.5 for a model category, here the
Kan–Quillen model structure on simplicial sets. It says that the comparison map from the upper left
corner to the pullback of any fibrant replacement of the cospan is a weak equivalence. -/
def splitHomotopyPushout : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
    let Map (M N : ChainComplex A ℤ) (p : ℤ) : Type v := ∀ k : ℤ, M.X k ⟶ N.X (k + p)
    let d {M N : ChainComplex A ℤ} {p q : ℤ} (h : p = q + 1) (f : Map M N p) : Map M N q :=
      fun k => f k ≫ N.d (k + p) (k + q) -
        p.negOnePow • M.d k (k - 1) ≫ f (k - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let IsTrunc {M Q : ChainComplex A ℤ} (T : ChainComplex AddCommGrpCat.{v} ℕ)
        (i : ∀ n : ℕ, T.X n →+ ∀ k : ℤ, M.X k ⟶ Q.X (k + n)) : Prop :=
      (∀ (n : ℕ) (x : T.X (n + 1)), i n (T.d (n + 1) n x) = d (by lia) (i (n + 1) x)) ∧
      (∀ n : ℕ, 0 < n → Function.Bijective (i n)) ∧
      Function.Injective (i 0) ∧
      ∀ y : ∀ k : ℤ, M.X k ⟶ Q.X (k + (0 : ℕ)), (∃ x, i 0 x = y) ↔
        d (by lia : ((0 : ℕ) : ℤ) = -1 + 1) y = 0
    let DK : ChainComplex AddCommGrpCat.{v} ℕ ⥤ SimplicialObject AddCommGrpCat.{v} :=
      AlgebraicTopology.DoldKan.Γ₀
    let U : SimplicialObject AddCommGrpCat.{v} ⥤ SSet.{v} :=
      (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})
    letI : ModelCategory SSet.{v} := kanQuillenModelCategory
    ∀ (M M' N N' : ChainComplex A ℤ) (f : M ⟶ M') (g : M ⟶ N) (g' : M' ⟶ N') (f' : N ⟶ N'),
      IsPushout f g g' f' → (∀ p : ℤ, ∃ r : M'.X p ⟶ M.X p, f.f p ≫ r = 𝟙 (M.X p)) →
        ∀ (Q : ChainComplex A ℤ) (T : ChainComplex A ℤ → ChainComplex AddCommGrpCat.{v} ℕ)
          (i : ∀ (K : ChainComplex A ℤ) (n : ℕ), (T K).X n →+ ∀ k : ℤ, K.X k ⟶ Q.X (k + n)),
          (∀ K : ChainComplex A ℤ, IsTrunc (T K) (i K)) →
            ∃ t : ∀ {K L : ChainComplex A ℤ}, (K ⟶ L) → (T L ⟶ T K),
              (∀ (K L : ChainComplex A ℤ) (w : K ⟶ L) (n : ℕ) (x : (T L).X n) (k : ℤ),
                i K n ((t w).f n x) k = w.f k ≫ i L n x k) ∧
              ∃ sq : CommSq (U.map (DK.map (t f'))) (U.map (DK.map (t g')))
                  (U.map (DK.map (t g))) (U.map (DK.map (t f))),
                IsHomotopyPullback sq

end HASpec
