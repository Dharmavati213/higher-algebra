module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open scoped DirectSum Simplicial TensorProduct

universe w v u

namespace HASpec

/-- Higher Algebra, Construction 1.3.1.13. The underlying simplicial category of a differential
graded category.

The mapping spaces use the following text.
* `IsTrunc d T i` says that `T` is the truncation to degrees `≥ 0` of a chain complex with groups
  `A p` and differential `d`, with inclusion `i`. In positive degrees `i` is bijective. In degree
  zero it is injective and its image is the kernel of the differential. Complexes that vanish in
  negative degrees are replaced by `ChainComplex _ ℕ`. Every complex has a truncation, unique up to
  a unique isomorphism, and the claims hold for every choice.
* `DK` is the Dold–Kan functor, Mathlib's `AlgebraicTopology.DoldKan.Γ₀`. `U` takes the underlying
  simplicial set.
* `top s` is the `n`-chain of an `n`-simplex `s` of `U (DK T)`. It is the projection of `s` to the
  summand `T.X n` that belongs to the identity of `[n]`.
* `front p s` and `back p s` are the restrictions of an `n`-simplex `s` to the vertices `0, …, p`
  and to the vertices `p, …, n`.

There are three claims.
* A simplex `s` of `U (DK T)` is determined by the chains of all its restrictions `α^* s`. So the
  formulas below determine the simplicial maps that they describe.
* The composite of the truncation `τ`, of `DK` and of `U` is a right-lax monoidal functor from chain
  complexes to simplicial sets. The complexes are those of `k`-modules, and the source has the
  integers for `k`. Here `k` lies in the lowest universe, because the unit complex contains `k`. The
  tensor product of complexes is described as in Remark 1.3.1.4, which also says that it exists. The
  element `t h x y` stands for `x ⊗ y`, and `u₀` is the generator of the unit. Simplicial sets have
  the cartesian product, and `LaxMonoidal` is Mathlib's notion. The structure maps come from the
  Alexander–Whitney map of Construction 1.2.3.22. The chain of the image of `(x, y)` is the sum
  over `0 ≤ p ≤ n` of `x ⊗ y` on the front `p`-face of `x` and the back `(n - p)`-face of `y`. The
  unit map has the chain `u₀` in dimension zero and zero in positive dimensions.
* Let `C`, `Map`, `comp`, `one` be a differential graded category over a commutative ring `k`,
  written as in Definition 1.3.1.1. Thus `comp h g f` is the composite of `g` and `f`, with a proof
  `h` that the degrees add up. The source takes the integers for `k`. Then there is a simplicial
  category with the same objects `C` whose mapping spaces are identified by `θ` with the simplicial
  sets `U (DK (T X Y))`, for truncations `T X Y` of `Map X Y`. Here `chain s` is the chain in
  `Map X Y` of a simplex `s` of the mapping space.
  - The identity of `X` has the chain `one X` in dimension zero. Its degenerate simplices have the
    chain zero in positive dimensions.
  - The chain of the composite of `n`-simplices `g` and `f` is the sum over `0 ≤ p ≤ n` of the
    composites of the chain of the front `p`-face of `g` with the chain of the back `(n - p)`-face
    of `f`. By the first claim this determines the composition.

A simplicial category is a category enriched in simplicial sets, Mathlib's `EnrichedCategory SSet`,
as in the HTT library. Mathlib writes the composition as a map from the product of the mapping
spaces of `(X, Y)` and `(Y, Z)`. The Alexander–Whitney map depends on the order of the factors. Here
the order is that of the composition `Map Y Z ⊗ Map X Y → Map X Z` in Definition 1.3.1.1, so `g`
comes first and no signs occur. -/
def dgUnderlyingSimplicialCategory : Prop :=
  let IsTrunc {A : ℤ → Type v} [∀ p, AddCommGroup (A p)] (d : ∀ p q : ℤ, A p → A q)
      (T : ChainComplex AddCommGrpCat.{v} ℕ) (i : ∀ n : ℕ, T.X n →+ A n) : Prop :=
    (∀ (n : ℕ) (x : T.X (n + 1)), i n (T.d (n + 1) n x) = d (n + 1 : ℕ) n (i (n + 1) x)) ∧
    (∀ n : ℕ, 0 < n → Function.Bijective (i n)) ∧
    Function.Injective (i 0) ∧
    ∀ y : A (0 : ℕ), (∃ x, i 0 x = y) ↔ d (0 : ℕ) (-1) y = 0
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
  (∀ (T : ChainComplex AddCommGrpCat.{v} ℕ) (n : ℕ) (s s' : (U.obj (DK.obj T)) _⦋n⦌),
    (∀ (m : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌),
      top ((U.obj (DK.obj T)).map α.op s) = top ((U.obj (DK.obj T)).map α.op s')) → s = s') ∧
  (∀ (k : Type) [CommRing k] (_ : MonoidalCategory (ChainComplex (ModuleCat.{v} k) ℤ))
    (t : ∀ {M N : ChainComplex (ModuleCat.{v} k) ℤ} {p q n : ℤ}, p + q = n →
      (M.X p →ₗ[k] N.X q →ₗ[k] (M ⊗ N).X n))
    (u₀ : (𝟙_ (ChainComplex (ModuleCat.{v} k) ℤ)).X 0),
    (∀ M N : ChainComplex (ModuleCat.{v} k) ℤ,
      (∀ (p q n : ℤ) (h : p + q = n) (x : M.X p) (y : N.X q),
        (M ⊗ N).d n (n - 1) (t h x y) =
          t (by lia : p - 1 + q = n - 1) (M.d p (p - 1) x) y +
            p.negOnePow • t (by lia : p + (q - 1) = n - 1) x (N.d q (q - 1) y)) ∧
      ∀ n : ℤ, Function.Bijective
        (DirectSum.toModule k {i : ℤ × ℤ // i.1 + i.2 = n} ((M ⊗ N).X n)
          (fun i => TensorProduct.lift (t i.2)) :
          (⨁ i : {i : ℤ × ℤ // i.1 + i.2 = n}, M.X i.1.1 ⊗[k] N.X i.1.2) → (M ⊗ N).X n)) →
    (Function.Bijective (fun a : k => a • u₀) ∧
      ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ChainComplex (ModuleCat.{v} k) ℤ)).X n)) →
    (∀ (M M' N N' : ChainComplex (ModuleCat.{v} k) ℤ) (φ : M ⟶ M') (ψ : N ⟶ N')
      (p q n : ℤ) (h : p + q = n) (x : M.X p) (y : N.X q),
      (φ ⊗ₘ ψ).f n (t h x y) = t h (φ.f p x) (ψ.f q y)) →
    (∀ (M N P : ChainComplex (ModuleCat.{v} k) ℤ) (p q r a b n : ℤ) (hpq : p + q = a)
      (hqr : q + r = b) (ha : a + r = n) (hb : p + b = n) (x : M.X p) (y : N.X q) (z : P.X r),
      (α_ M N P).hom.f n (t ha (t hpq x y) z) = t hb x (t hqr y z)) →
    (∀ (M : ChainComplex (ModuleCat.{v} k) ℤ) (p : ℤ) (x : M.X p),
      (λ_ M).hom.f p (t (zero_add p) u₀ x) = x ∧ (ρ_ M).hom.f p (t (add_zero p) x u₀) = x) →
    ∀ (τ : ChainComplex (ModuleCat.{v} k) ℤ ⥤ ChainComplex AddCommGrpCat.{v} ℕ)
      (i : ∀ (M : ChainComplex (ModuleCat.{v} k) ℤ) (n : ℕ), (τ.obj M).X n →+ M.X (n : ℤ)),
      (∀ M, IsTrunc (fun p q => M.d p q) (τ.obj M) (i M)) →
      (∀ (M N : ChainComplex (ModuleCat.{v} k) ℤ) (φ : M ⟶ N) (n : ℕ) (x : (τ.obj M).X n),
        i N n ((τ.map φ).f n x) = φ.f n (i M n x)) →
      ∃ L : (τ ⋙ DK ⋙ U).LaxMonoidal,
        (∀ z : (𝟙_ SSet.{v}) _⦋0⦌, i _ 0 (top (L.ε.app (op ⦋0⦌) z)) = u₀) ∧
        (∀ (n : ℕ) (z : (𝟙_ SSet.{v}) _⦋n + 1⦌),
          i _ (n + 1) (top (L.ε.app (op ⦋n + 1⦌) z)) = 0) ∧
        ∀ (M N : ChainComplex (ModuleCat.{v} k) ℤ) (n : ℕ)
          (x : ((τ ⋙ DK ⋙ U).obj M) _⦋n⦌) (y : ((τ ⋙ DK ⋙ U).obj N) _⦋n⦌),
          i _ n (top ((L.μ M N).app (op ⦋n⦌) (x, y))) =
            ∑ p : Fin (n + 1), t (by lia : ((p : ℕ) : ℤ) + (n - p : ℕ) = n)
              (i M p (top (front p x))) (i N (n - p) (top (back p y)))) ∧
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
      (∀ X Y : C, IsTrunc (fun p q => (Map X Y).d p q) (T X Y) (i X Y)) →
      ∃ (_ : EnrichedCategory SSet.{v} C)
        (θ : ∀ X Y : C, (X ⟶[SSet.{v}] Y) ≅ U.obj (DK.obj (T X Y))),
        let chain {X Y : C} {n : ℕ} (s : (X ⟶[SSet.{v}] Y) _⦋n⦌) : (Map X Y).X (n : ℤ) :=
          i X Y n (top ((θ X Y).hom.app (op ⦋n⦌) s))
        (∀ (X : C) (z : (𝟙_ SSet.{v}) _⦋0⦌), chain ((eId SSet.{v} X).app (op ⦋0⦌) z) = one X) ∧
        (∀ (X : C) (n : ℕ) (z : (𝟙_ SSet.{v}) _⦋n + 1⦌),
          chain ((eId SSet.{v} X).app (op ⦋n + 1⦌) z) = 0) ∧
        ∀ (X Y Z : C) (n : ℕ) (f : (X ⟶[SSet.{v}] Y) _⦋n⦌) (g : (Y ⟶[SSet.{v}] Z) _⦋n⦌),
          chain ((eComp SSet.{v} X Y Z).app (op ⦋n⦌) (f, g)) =
            ∑ p : Fin (n + 1), comp (by lia : ((p : ℕ) : ℤ) + (n - p : ℕ) = n)
              (chain (front p g)) (chain (back p f))

end HASpec
