module

public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import Mathlib.AlgebraicTopology.MooreComplex

@[expose] public section

open CategoryTheory Finset Opposite LeanFormalizations.Quasicategories
open scoped Simplicial

universe w v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.1.12. The right mapping spaces of the differential graded nerve.

First part. For vertices `x`, `y` of a simplicial set `D` the library has the simplicial set
`rightMappingSpace x y`, the printed `Hom^R_D(x, y)`. Its `n`-simplices are maps from the join of
`Δ[n]` and a point to `D`. The function `simplex` turns such a map into an `(n + 1)`-simplex of `D`.
The first part compares this with the printed definition. The function `simplex` is a bijection
onto the `(n + 1)`-simplices whose face on the vertices `0, …, n` is constant at `x` and whose last
vertex is `y`. An operator `α` acts as the operator `β` that extends `α` and preserves the last
vertex. The source assumes that `D` is an ∞-category, but this is not needed here.

Second part. Let `C`, `Map`, `comp`, `one` be a differential graded category over a commutative
ring `k`, written as in Definition 1.3.1.1. The source takes the integers for `k`. `IsSub`, `Fam`,
`Eqn` and `op` are the text of Construction 1.3.1.6. `N` is any simplicial set with bijections `e`
that identify its simplices and operators with these data. By Example 1.3.1.8 the vertices of `N`
are the objects of `C`. Let `x`, `y` be vertices with objects `X`, `Y`. There are three claims.

* The bijections `E`. An `n`-simplex is a family `f` of elements `f I h` of degree `m ≥ 0` in
  `Map X Y`, for the subsets `I` of `[n + 1]` that contain `n + 1` and have `m + 1` other elements
  `i_m < … < i_0`. This is `EndFam`. The condition `EndEqn` is the printed equation
  `- d f_I = ∑ (-1)^j f_{I - {i_j}}` over `0 ≤ j ≤ m`. For `i = i_j` there are `j` elements of `I`
  strictly between `i` and `n + 1`. If `m = 0`, the only printed term belongs to the set `{n + 1}`,
  for which no element is given. It has to be read as zero, so that `d f_I = 0`. The element `f_I`
  is the one that the `(n + 1)`-simplex of `N` has for `I`. This is stated as an equality of triples
  because the objects of the simplex agree with `X` and `Y` only up to equality.
* The bijections `Φ`. An `n`-simplex is a chain map from the normalized complex `N_*(ℤ Δ^n)` to
  `Map X Y`. The complex is `NZ.obj Δ[n]`, and `incl` is its inclusion in the free abelian groups on
  the simplices of `Δ[n]`. It vanishes in negative degrees, so a chain map is a sequence `φ` of
  homomorphisms with `IsChain φ`. The change of signs is the factor `(-1)^(m (m - 1) / 2)` in degree
  `m`. The chain map of `f` is the restriction of the homomorphism that sends an injective
  `σ : [m] → [n]` to this sign times `f_I`, where `I` consists of `n + 1` and the image of `σ`, and
  that sends all other `σ` to zero. The bijections are natural in `[n]`.
* The isomorphism `θ` from the mapping space to the Dold–Kan construction of the truncation of
  `Map X Y`. `IsTrunc T i` says that `T` is the truncation to degrees `≥ 0` with inclusion `i`.
  Complexes that vanish in negative degrees are replaced by `ChainComplex _ ℕ`, and `T` exists and
  is unique up to a unique isomorphism. `DK` is Mathlib's `AlgebraicTopology.DoldKan.Γ₀`, `U` takes
  the underlying simplicial set, and `uliftFunctor` only adjusts the universe. There is exactly one
  isomorphism `θ` with the property `Top`: the projection of `θ s` to the summand `T_n` of `DK_n(T)`
  that belongs to the identity of `[n]` is the sign above times the element `f_I` for `I = [n + 1]`.
  This `θ` is the isomorphism that Lemma 1.2.3.12 gives. That is, the homomorphisms from
  `ℤ Δ^n` to `DK(T)` that belong to the simplex `θ s` map `N_m(ℤ Δ^n)` to the summand `T_m` of the
  identity of `[m]`, and there they are the chain map `Φ s`. -/
def dgNerveMappingSpace : Prop :=
  let simplex {D : SSet.{max w v}} {x y : D _⦋0⦌} {n : ℕ} (s : (rightMappingSpace x y) _⦋n⦌) :
      D _⦋n + 1⦌ :=
    SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫
      (rightMappingSpaceHomEquiv Δ[n] x y (SSet.yonedaEquiv.symm s)).val)
  (∀ (D : SSet.{max w v}) (x y : D _⦋0⦌),
    (∀ n : ℕ, Function.Injective (simplex (x := x) (y := y) (n := n))) ∧
    (∀ (n : ℕ) (t : D _⦋n + 1⦌), (∃ s : (rightMappingSpace x y) _⦋n⦌, simplex s = t) ↔
      D.δ (Fin.last (n + 1)) t = D.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x ∧
        D.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op t = y) ∧
    ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (β : ⦋m + 1⦌ ⟶ ⦋n + 1⦌),
      (∀ i : Fin (m + 1), β.toOrderHom i.castSucc = (α.toOrderHom i).castSucc) →
      β.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) →
        ∀ s : (rightMappingSpace x y) _⦋n⦌,
          simplex ((rightMappingSpace x y).map α.op s) = D.map β.op (simplex s)) ∧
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
    let IsSub {n : ℕ} (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : Prop :=
      a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) ∧ #I = m + 2
    let Fam (n : ℕ) : Type (max w v) :=
      Σ X : Fin (n + 1) → C, ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)} {m : ℤ},
        IsSub I a b m → (Map (X a) (X b)).X m
    let Eqn {n : ℕ} (x : Fam n) : Prop :=
      ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (h : IsSub I a b m),
        (Map (x.1 a) (x.1 b)).d m (m - 1) (x.2 I h) =
          ∑ i : {i // i ∈ I ∧ a < i ∧ i < b}, (-1 : ℤ) ^ #{j ∈ I | i.1 < j} •
            (x.2 (I.erase i) (by grind : IsSub _ a b (m - 1)) -
              comp (by
                  grind [card_union_add_card_inter,
                    show {j ∈ I | i.1 ≤ j} ∪ {j ∈ I | j ≤ i.1} = I by grind,
                    show {j ∈ I | i.1 ≤ j} ∩ {j ∈ I | j ≤ i.1} = {i.1} by grind] :
                  (#{j ∈ I | i.1 ≤ j} - 2 : ℤ) + (#{j ∈ I | j ≤ i.1} - 2) = m - 1)
                (x.2 {j ∈ I | i.1 ≤ j} (by grind : IsSub _ i b _))
                (x.2 {j ∈ I | j ≤ i.1} (by grind : IsSub _ a i _)))
    let op {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam n) : Fam m :=
      ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
        open Classical in
        if hα : Set.InjOn α J then
          x.2 (J.image α) (by
            grind [card_image_of_injOn, Set.InjOn, α.monotone h.2.2.1.le, OrderHom.monotone,
              Monotone] : IsSub _ (α a) (α b) q)
        else if hJ : #J = 2 ∧ α a = α b then cast (by grind) (one (x.1 (α a)))
        else 0⟩
    ∀ (N : SSet.{max w v}) (e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam n // Eqn x}),
      (∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
        (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1) →
    ∀ x y : N _⦋0⦌,
      let X : C := (e 0 x).1.1 0
      let Y : C := (e 0 y).1.1 0
      let IsEnd {n : ℕ} (I : Finset (Fin (n + 2))) (m : ℤ) : Prop :=
        0 ≤ m ∧ Fin.last (n + 1) ∈ I ∧ #I = m + 2
      let EndFam (n : ℕ) : Type v :=
        ∀ (I : Finset (Fin (n + 2))) {m : ℤ}, IsEnd I m → (Map X Y).X m
      let EndEqn {n : ℕ} (f : EndFam n) : Prop :=
        ∀ (I : Finset (Fin (n + 2))) (m : ℤ) (h : IsEnd I m),
          -(Map X Y).d m (m - 1) (f I h) =
            if h₀ : m = 0 then 0
            else ∑ i : {i // i ∈ I ∧ i < Fin.last (n + 1)},
              (-1 : ℤ) ^ #{j ∈ I | i.1 < j ∧ j < Fin.last (n + 1)} •
                f (I.erase i) (by grind : IsEnd _ (m - 1))
      let sign (m : ℕ) : ℤ := (-1) ^ (m * (m - 1) / 2)
      let NZ : SSet.{v} ⥤ ChainComplex AddCommGrpCat.{v} ℕ :=
        (SimplicialObject.whiskering _ _).obj AddCommGrpCat.free ⋙
          AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{v}
      let incl {n m : ℕ} (z : (NZ.obj Δ[n]).X m) : FreeAbelianGroup ((Δ[n] : SSet.{v}) _⦋m⦌) :=
        (AlgebraicTopology.NormalizedMooreComplex.objX
          (((SimplicialObject.whiskering _ _).obj AddCommGrpCat.free).obj Δ[n]) m).arrow z
      let IsChain {K : ChainComplex AddCommGrpCat.{v} ℕ}
          (φ : ∀ m : ℕ, K.X m →+ (Map X Y).X (m : ℤ)) : Prop :=
        (∀ (m : ℕ) (z : K.X (m + 1)),
          (Map X Y).d (m + 1 : ℕ) m (φ (m + 1) z) = φ m (K.d (m + 1) m z)) ∧
        ∀ z : K.X 0, (Map X Y).d (0 : ℕ) (-1) (φ 0 z) = 0
      let IsTrunc (T : ChainComplex AddCommGrpCat.{v} ℕ)
          (i : ∀ n : ℕ, T.X n →+ (Map X Y).X (n : ℤ)) : Prop :=
        (∀ (n : ℕ) (t : T.X (n + 1)),
          i n (T.d (n + 1) n t) = (Map X Y).d (n + 1 : ℕ) n (i (n + 1) t)) ∧
        (∀ n : ℕ, 0 < n → Function.Bijective (i n)) ∧
        Function.Injective (i 0) ∧
        ∀ f : (Map X Y).X (0 : ℕ), (∃ t, i 0 t = f) ↔ (Map X Y).d (0 : ℕ) (-1) f = 0
      let DK : ChainComplex AddCommGrpCat.{v} ℕ ⥤ SimplicialObject AddCommGrpCat.{v} :=
        AlgebraicTopology.DoldKan.Γ₀
      let U : SimplicialObject AddCommGrpCat.{v} ⥤ SSet.{v} :=
        (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})
      ∃ E : ∀ n : ℕ, (rightMappingSpace x y) _⦋n⦌ ≃ {f : EndFam n // EndEqn f},
        (∀ (n : ℕ) (s : (rightMappingSpace x y) _⦋n⦌) (I : Finset (Fin (n + 2)))
            (a : Fin (n + 2)) (m : ℤ) (h : IsSub I a (Fin.last (n + 1)) m) (h' : IsEnd I m),
          (⟨_, _, (e (n + 1) (simplex s)).1.2 I h⟩ : Σ X Y : C, (Map X Y).X m) =
            ⟨X, Y, (E n s).1 I h'⟩) ∧
        ∃ Φ : ∀ n : ℕ, (rightMappingSpace x y) _⦋n⦌ ≃
            {φ : ∀ m : ℕ, (NZ.obj Δ[n]).X m →+ (Map X Y).X (m : ℤ) // IsChain φ},
          (∀ (n : ℕ) (s : (rightMappingSpace x y) _⦋n⦌) (m : ℕ) (z : (NZ.obj Δ[n]).X m),
            (Φ n s).1 m z = FreeAbelianGroup.lift (fun σ : (Δ[n] : SSet.{v}) _⦋m⦌ =>
              open Classical in
              if hσ : Function.Injective σ then
                sign m • (E n s).1
                  (insert (Fin.last (n + 1)) (univ.image fun i => (σ i).castSucc))
                  (by
                    refine ⟨by lia, mem_insert_self _ _, ?_⟩
                    rw [card_insert_of_notMem (by simp), card_image_of_injective univ
                      (f := fun i => (σ i).castSucc)
                      fun a b h => hσ (Fin.castSucc_injective _ h)]
                    simp; lia : IsEnd _ m)
              else 0) (incl z)) ∧
          (∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : (rightMappingSpace x y) _⦋n⦌) (q : ℕ)
              (z : (NZ.obj Δ[m]).X q),
            (Φ m ((rightMappingSpace x y).map α.op s)).1 q z =
              (Φ n s).1 q ((NZ.map (SSet.stdSimplex.map α)).f q z)) ∧
          ∀ (T : ChainComplex AddCommGrpCat.{v} ℕ) (i : ∀ n : ℕ, T.X n →+ (Map X Y).X (n : ℤ)),
            IsTrunc T i →
            let S := AlgebraicTopology.DoldKan.Γ₀.splitting T
            let Top (θ : rightMappingSpace x y ≅
                SSet.uliftFunctor.{w, v}.obj (U.obj (DK.obj T))) : Prop :=
              ∀ (n : ℕ) (s : (rightMappingSpace x y) _⦋n⦌),
                i n (S.πSummand (SimplicialObject.Splitting.IndexSet.id (.op ⦋n⦌))
                    (θ.hom.app (.op ⦋n⦌) s).down) =
                  sign n • (E n s).1 univ (by simp [IsEnd])
            (∃! θ, Top θ) ∧
            ∀ θ, Top θ → ∀ (n : ℕ) (s : (rightMappingSpace x y) _⦋n⦌) (m : ℕ)
                (z : (NZ.obj Δ[n]).X m), ∃ t : T.X m, i m t = (Φ n s).1 m z ∧
              (S.cofan (.op ⦋m⦌)).inj (SimplicialObject.Splitting.IndexSet.id (.op ⦋m⦌)) t =
                FreeAbelianGroup.lift (fun σ : (Δ[n] : SSet.{v}) _⦋m⦌ =>
                  (DK.obj T).map (SSet.stdSimplex.objEquiv σ).op
                    (θ.hom.app (.op ⦋n⦌) s).down) (incl z)

end HASpec
