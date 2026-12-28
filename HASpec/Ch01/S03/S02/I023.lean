module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory MonoidalCategory Opposite
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.2.23, with the construction before it. Let `A` be an additive
category in which all idempotents split. The Dold–Kan functor from chain complexes in degrees `≥ 0`
to simplicial objects of `A` is a simplicial functor, and it is a weak equivalence of simplicial
categories.

Chain complexes are indexed by all integers and their differentials lower the degree by one.
`ChGeZero` consists of the complexes whose terms in negative degrees are zero objects. `res`
forgets these terms, and `DK` is `res` followed by Mathlib's Dold–Kan functor
`AlgebraicTopology.DoldKan.Γ₀`. The map `proj M n` is the projection of `DK_n(M)` to the summand
`M_n` that belongs to the identity of `[n]`.

The simplicial category of complexes is Construction 1.3.1.13 for the differential graded category
of Definition 1.3.2.1.
* `Map M N p` is the product over all integers `k` of the groups `M.X k ⟶ N.X (k + p)`, and `d` is
  the printed differential, `d` after `f` minus `(-1) ^ p` times `f` after `d`. The maps `XIsoOfEq`
  identify `N.X a` with `N.X b` for `a = b`.
* `comp h g f` is `g` after `f`, with a proof `h` that the degrees add up.
* `IsTrunc T i` says that `T` is the truncation of `Map M N` to degrees `≥ 0`, with inclusion `i`.
  Every complex has a truncation, and the claims hold for every choice.
* `U T` is the simplicial set of the simplicial group `DK(T)`, and `top s` is the `n`-chain of an
  `n`-simplex `s`, the projection of `s` to the summand `T_n` of the identity of `[n]`.
* `IsSimplicial S θ` says that `S` is the simplicial category of Construction 1.3.1.13. Its mapping
  spaces are identified by `θ` with `U (T M N)`. The vertex of a chain map `f` has the chain `f`.
  The chain of a composite is the Alexander–Whitney sum over `0 ≤ p ≤ n` of the composites of the
  chain of the front `p`-face of `g` with the chain of the back `(n - p)`-face of `f`. `chain s` is
  the chain of `s` in `Map M N`. A degenerate simplex has the chain zero, so this also fixes the
  identities.

The simplicial category of simplicial objects is Mathlib's instance. An `n`-simplex of its mapping
space from `X` to `Y` is a family of maps `X_m ⟶ Y_m`, one for each map `x` from `[m]` to `[n]`,
which is compatible with the operators. This is a map from `ℤ Δ^n ⊗ X` to `Y`. The clause on tensor
products in Proposition 1.3.2.22 proves the printed characterization of these mapping spaces.

`IsDK φ` says that `φ` is the printed map on mapping spaces. The source defines it on a map from a
finite simplicial set `K` to `Map M N`, naturally in `K`. So it is determined by the case where `K`
is `Δ^n` and the map is an `n`-simplex `s`. There the source composes the Alexander–Whitney map from
`N(ℤ Δ^n ⊗ DK(M))` to `N(ℤ Δ^n) ⊗ M` with the map `N(ℤ Δ^n) ⊗ M ⟶ N` that belongs to `s`. The
component at a simplex `x` of `Δ^n`, followed by the projection `proj N m`, is therefore a sum over
`0 ≤ p ≤ m`. First restrict `DK_m(M)` to the back `(m - p)`-face and project it
to `M_{m-p}`. Then apply the chain of the restriction of `s` to the front `p`-face of `x`. The first
factor `ℤ Δ^n` takes the front face, as in Construction 1.2.3.22.

The claims are as follows.
* The simplicial category of complexes exists.
* `DK` is an equivalence of ordinary categories. This is Theorem 1.2.3.7, which the text recalls.
* There is exactly one family `φ` with `IsDK φ`.
* It respects the identities and the composition. So `DK` with `φ` is a simplicial functor `F`. On
  vertices, that is on chain maps, `F` is the ordinary functor `DK`.
* Each map `φ M N` is a weak homotopy equivalence of simplicial sets.
* `F` is essentially surjective on homotopy categories. Together these say that `F` is a weak
  equivalence of simplicial categories. This is the HTT library's notion
  `SimplicialFunctor.IsGeometricEquivalence`, the equivalences of HTT Definition 1.1.4.4.
* `F` is not an equivalence of simplicial categories in the strict sense, because some `φ M N` is
  not an isomorphism. The source states this without an assumption on `A`. It needs an object of
  `A` that is not zero. If all objects are zero, then all mapping spaces are points. -/
def doldKanWeakEquivalence : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A] [IsIdempotentComplete A],
    let Map (M N : ChainComplex A ℤ) (p : ℤ) : Type v := ∀ k : ℤ, M.X k ⟶ N.X (k + p)
    let d {M N : ChainComplex A ℤ} {p q : ℤ} (h : p = q + 1) (f : Map M N p) : Map M N q :=
      fun k => f k ≫ N.d (k + p) (k + q) -
        p.negOnePow • M.d k (k - 1) ≫ f (k - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let comp {M N P : ChainComplex A ℤ} {p q r : ℤ} (h : p + q = r) (g : Map N P p)
        (f : Map M N q) : Map M P r := fun k => f k ≫ g (k + q) ≫ (P.XIsoOfEq (by lia)).hom
    let ChGeZero : ObjectProperty (ChainComplex A ℤ) := fun M => ∀ n < 0, IsZero (M.X n)
    let res : ChGeZero.FullSubcategory ⥤ ChainComplex A ℕ :=
      { obj := fun M =>
          { X := fun n => M.obj.X n
            d := fun i j => M.obj.d i j
            shape := fun i j h => M.obj.shape _ _ fun h' => h (by simp at h' ⊢; lia)
            d_comp_d' := fun i j k _ _ => M.obj.d_comp_d _ _ _ }
        map := fun f => { f := fun n => f.hom.f n, comm' := fun i j _ => f.hom.comm _ _ } }
    let DK : ChGeZero.FullSubcategory ⥤ SimplicialObject A := res ⋙ AlgebraicTopology.DoldKan.Γ₀
    let proj (M : ChGeZero.FullSubcategory) (n : ℕ) : (DK.obj M) _⦋n⦌ ⟶ M.obj.X n :=
      (AlgebraicTopology.DoldKan.Γ₀.splitting (res.obj M)).πSummand
        (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))
    let front {n : ℕ} (p : Fin (n + 1)) : ⦋p⦌ ⟶ ⦋n⦌ := SimplexCategory.subinterval 0 p (by lia)
    let back {n : ℕ} (p : Fin (n + 1)) : ⦋n - p⦌ ⟶ ⦋n⦌ :=
      SimplexCategory.subinterval p (n - p) (by lia)
    let U : ChainComplex AddCommGrpCat.{v} ℕ ⥤ SSet.{v} := AlgebraicTopology.DoldKan.Γ₀ ⋙
      (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})
    let top {T : ChainComplex AddCommGrpCat.{v} ℕ} {n : ℕ} (s : (U.obj T) _⦋n⦌) : T.X n :=
      (AlgebraicTopology.DoldKan.Γ₀.splitting T).πSummand
        (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) s
    let IsTrunc {M N : ChainComplex A ℤ} (T : ChainComplex AddCommGrpCat.{v} ℕ)
        (i : ∀ n : ℕ, T.X n →+ Map M N n) : Prop :=
      (∀ (n : ℕ) (x : T.X (n + 1)),
        i n (T.d (n + 1) n x) = d (by lia : ((n + 1 : ℕ) : ℤ) = n + 1) (i (n + 1) x)) ∧
      (∀ n : ℕ, 0 < n → Function.Bijective (i n)) ∧
      Function.Injective (i 0) ∧
      ∀ y : Map M N (0 : ℕ), (∃ x, i 0 x = y) ↔ d (by lia : ((0 : ℕ) : ℤ) = -1 + 1) y = 0
    ∀ (T : ChGeZero.FullSubcategory → ChGeZero.FullSubcategory → ChainComplex AddCommGrpCat.{v} ℕ)
      (i : ∀ (M N : ChGeZero.FullSubcategory) (n : ℕ), (T M N).X n →+ Map M.obj N.obj n),
      (∀ M N, IsTrunc (T M N) (i M N)) →
      let IsSimplicial (_ : SimplicialCategory ChGeZero.FullSubcategory)
          (θ : ∀ M N : ChGeZero.FullSubcategory, (M ⟶[SSet.{v}] N) ≅ U.obj (T M N)) : Prop :=
        let chain {M N : ChGeZero.FullSubcategory} {n : ℕ} (s : (M ⟶[SSet.{v}] N) _⦋n⦌) :
          Map M.obj N.obj n := i M N n (top ((θ M N).hom.app (op ⦋n⦌) s))
        (∀ (M N : ChGeZero.FullSubcategory) (f : M ⟶ N) (z : (𝟙_ SSet.{v}) _⦋0⦌) (k : ℤ),
          chain ((eHomEquiv SSet.{v} f).app (op ⦋0⦌) z) k =
            f.hom.f k ≫ (N.obj.XIsoOfEq (by simp)).hom) ∧
        ∀ (M N P : ChGeZero.FullSubcategory) (n : ℕ) (f : (M ⟶[SSet.{v}] N) _⦋n⦌)
          (g : (N ⟶[SSet.{v}] P) _⦋n⦌),
          chain ((eComp SSet.{v} M N P).app (op ⦋n⦌) (f, g)) =
            ∑ p : Fin (n + 1), comp (by lia : ((p : ℕ) : ℤ) + (n - p : ℕ) = n)
              (chain ((N ⟶[SSet.{v}] P).map (front p).op g))
              (chain ((M ⟶[SSet.{v}] N).map (back p).op f))
      (∃ S θ, IsSimplicial S θ) ∧
      DK.IsEquivalence ∧
      ∀ (S : SimplicialCategory ChGeZero.FullSubcategory)
        (θ : ∀ M N : ChGeZero.FullSubcategory, (M ⟶[SSet.{v}] N) ≅ U.obj (T M N)),
        IsSimplicial S θ →
        let IsDK (φ : ∀ M N : ChGeZero.FullSubcategory,
            (M ⟶[SSet.{v}] N) ⟶ (DK.obj M ⟶[SSet.{v}] DK.obj N)) : Prop :=
          ∀ (M N : ChGeZero.FullSubcategory) (n : ℕ) (s : (M ⟶[SSet.{v}] N) _⦋n⦌) (m : ℕ)
            (x : ⦋m⦌ ⟶ ⦋n⦌),
            ((φ M N).app (op ⦋n⦌) s).app (op ⦋m⦌) x.op ≫ proj N m =
              ∑ p : Fin (m + 1), (DK.obj M).map (back p).op ≫ proj M (m - p) ≫
                i M N p (top ((θ M N).hom.app (op ⦋p⦌)
                  ((M ⟶[SSet.{v}] N).map (front p ≫ x).op s))) (m - p : ℕ) ≫
                (N.obj.XIsoOfEq (by lia)).hom
        (∃! φ, IsDK φ) ∧
        ∀ φ, IsDK φ →
          ∃ (h₁ : ∀ M, eId SSet.{v} M ≫ φ M M = eId SSet.{v} (DK.obj M))
            (h₂ : ∀ M N P, eComp SSet.{v} M N P ≫ φ M P =
              (φ M N ⊗ₘ φ N P) ≫ eComp SSet.{v} (DK.obj M) (DK.obj N) (DK.obj P)),
            let F : EnrichedFunctor SSet.{v} ChGeZero.FullSubcategory (SimplicialObject A) :=
              { obj := DK.obj, map := φ, map_id := h₁, map_comp := h₂ }
            (∀ (M N : ChGeZero.FullSubcategory) (f : M ⟶ N),
              eHomEquiv SSet.{v} f ≫ φ M N = eHomEquiv SSet.{v} (DK.map f)) ∧
            (∀ M N, simplicialGeometricWeakEquivalences (φ M N)) ∧
            SimplicialFunctor.IsEssentiallySurjective F ∧
            SimplicialFunctor.IsGeometricEquivalence F ∧
            ((∃ X : A, ¬IsZero X) → ∃ M N, ¬IsIso (φ M N))

end HASpec
