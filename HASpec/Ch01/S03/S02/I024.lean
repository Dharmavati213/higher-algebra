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

/-- Higher Algebra, Remark 1.3.2.24. Let `A` be an arbitrary additive category. It has a fully
faithful embedding into an additive category in which all idempotents split. The Dold–Kan functor
induces a fully faithful functor from the homotopy coherent nerve of the simplicial category of
chain complexes in degrees `≥ 0` to that of the simplicial category of simplicial objects of `A`.

The text for the two simplicial categories and for the functor is that of Proposition 1.3.2.23, now
without the assumption that idempotents split.
* `Map M N p` is the product over all integers `k` of the groups `M.X k ⟶ N.X (k + p)`, and `d` is
  the printed differential, `d` after `f` minus `(-1) ^ p` times `f` after `d`. The maps `XIsoOfEq`
  identify `N.X a` with `N.X b` for `a = b`. `comp h g f` is `g` after `f`, with a proof `h` that
  the degrees add up.
* `ChGeZero` consists of the complexes whose terms in negative degrees are zero objects. `res`
  forgets these terms, and `DK` is `res` followed by Mathlib's Dold–Kan functor
  `AlgebraicTopology.DoldKan.Γ₀`. The map `proj M n` is the projection of `DK_n(M)` to the summand
  `M_n` that belongs to the identity of `[n]`.
* `IsTrunc T i` says that `T` is the truncation of `Map M N` to degrees `≥ 0`, with inclusion `i`.
  `U T` is the simplicial set of the simplicial group `DK(T)`, and `top s` is the chain of an
  `n`-simplex `s`, its projection to the summand `T_n` of the identity of `[n]`.
* `IsSimplicial S θ` says that `S` is the simplicial category of Construction 1.3.1.13, with the
  chain maps as vertices and the Alexander–Whitney formula for the composition.
* `IsDK φ` is the formula for the map on mapping spaces that the text before Proposition 1.3.2.23
  constructs from the Alexander–Whitney map. On an `n`-simplex `s`, at a simplex `x` of `Δ^n` of
  dimension `m`, it is the sum over `0 ≤ p ≤ m`. The back `(m - p)`-face of `DK_m(M)` is projected
  to `M_{m-p}`. Then the chain of the restriction of `s` to the front `p`-face of `x` is applied.

The claims are as follows.
* There are an additive category `B` in which all idempotents split and a fully faithful functor
  from `A` to `B`. The functor is additive.
* The simplicial category of complexes exists. There is exactly one family `φ` with `IsDK φ`. It
  respects identities and composition, so it gives a simplicial functor `F`, which is `DK` on
  chain maps.
* The homotopy coherent nerves of both simplicial categories, Mathlib's `SimplicialNerve`, are
  ∞-categories, because all mapping spaces are Kan complexes.
* The maps `φ M N` are weak homotopy equivalences, and the functor of ∞-categories induced by `F`
  is fully faithful. This is the HTT library's notion `SimplicialMap.IsFullyFaithful`, HTT
  Definition 1.2.10.1. The source calls this functor an embedding. It means that the functor is
  fully faithful, not that it is injective on simplices. -/
def doldKanFullyFaithful : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
    (∃ (B : Type (max u v)) (_ : Category.{v} B) (_ : Preadditive B) (_ : HasFiniteBiproducts B)
      (J : A ⥤ B), IsIdempotentComplete B ∧ J.Additive ∧ J.Full ∧ J.Faithful) ∧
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
            (SimplicialNerve ChGeZero.FullSubcategory).Quasicategory ∧
            (SimplicialNerve (SimplicialObject A)).Quasicategory ∧
            (∀ M N, simplicialGeometricWeakEquivalences (φ M N)) ∧
            SimplicialMap.IsFullyFaithful (SimplicialNerve.map F)

end HASpec
