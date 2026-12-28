module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

open CategoryTheory Finset MonoidalCategory Opposite SimplicialThickening
open scoped Simplicial

universe w v u

namespace HASpec

/-- Higher Algebra, Construction 1.3.1.16, with the sentence after it on dimensions at most 2. The
comparison map from the homotopy coherent nerve of the underlying simplicial category to the
differential graded nerve.

Let `C`, `Map`, `comp`, `one` be a differential graded category over a commutative ring `k`,
written as in Definition 1.3.1.1. Thus `comp h g f` is the composite of `g` and `f`, with a proof
`h` that the degrees add up. The source takes the integers for `k`.

The differential graded nerve is given as in Construction 1.3.1.6, with the same text for `IsSub`,
`Fam`, `Eqn` and `op`. `N` is any simplicial set with bijections `e` that identify its simplices and
operators with the families that satisfy equation (1.1), which is `Eqn`.

The underlying simplicial category is given as in Construction 1.3.1.13, with the same text for
`IsTrunc`, `DK`, `U`, `top`, `front` and `back`. The complexes `T X Y`, with inclusions `i X Y`, are
truncations of `Map X Y` to degrees `≥ 0`. `C` carries any structure of a simplicial category whose
mapping spaces are identified by `θ` with the simplicial sets `U (DK (T X Y))`, such that the
identities and the composition have the chains given there. Construction 1.3.1.13 says that there
is such a structure. The composition is the Alexander–Whitney formula with the front face of `g`
and the back face of `f`. The homotopy coherent nerve is Mathlib's `SimplicialNerve C`.

The printed data are as follows.
* `chain s` is the printed `[s]`. For an `n`-simplex `s` of the mapping space it is the element of
  `Map X Y` in degree `n` that belongs to the projection of `s` to the summand `T_n` of `DK_n(T)`
  for the identity of `[n]`.
* `τ c σ` is the printed `τ_{I,σ}` of Notation 1.3.1.15. Here `a`, `b` are the printed `i₋`, `i₊`,
  and `c 0 > c 1 > … > c (m - 1)` are the other elements of `I`. So `c (j - 1)` is the printed
  `i_j`. The subset at the vertex `r` consists of `a`, `b` and of `c (σ j)` for the first `r`
  indices `j`.
* `IsComparison Θ` says that `Θ` is the map of the construction. It sends a simplicial functor `F`
  from `ℂ[Δ^n]` to `C` to the family with the objects `F j` and with the elements
  `f_I = ∑ sign(σ) [F(τ_{I,σ})]`, where the sum is over all permutations `σ` of `m` elements.

The conclusions are as follows.
* Both simplicial sets are ∞-categories.
* There is exactly one map `Θ` of simplicial sets with this property. This contains two claims of
  the source. The family `f_I` satisfies equation (1.1), because the values of `e n` do. The
  construction is compatible with the operators.
* This map is bijective on simplices of dimension at most 2. The source adds that it is generally
  not an isomorphism. That remark is not part of the statement.

The source also prints an equation for `d f_I` in the construction. It differs from equation (1.1)
and is wrong for odd `m`. It lists the elements of `I` in increasing order, against Notation
1.3.1.15, and the two terms in its bracket are interchanged. If `i_j` is read as the `j`-th element
in increasing order, the printed right side is `(-1)^m` times the right side of (1.1). So it agrees
with (1.1) for even `m` and is its negative for odd `m`.

For `m = 1` and `I = {a < i < b}` the printed equation reads
`d f_I = f_{a,b} - f_{i,b} ∘ f_{a,i}`. The simplex `τ_{I,σ}` is the edge from `{a, b}` to
`{a, i, b}`, so its boundary is `f_{i,b} ∘ f_{a,i} - f_{a,b}`. This is equation (1.1), and the
printed right side is its negative. For `m = 1` neither the order of the elements nor the choice
of front and back faces in the composition matters, so no such convention makes the printed
equation agree with (1.1). The printed formula for `f_I` is right with the decreasing order
`i_m < … < i_1`. The statement uses this formula and equation (1.1). -/
def dgNerveComparison : Prop :=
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
        (SimplicialObject.Splitting.IndexSet.id (.op ⦋n⦌)) s
    let front {S : SSet.{v}} {n : ℕ} (p : Fin (n + 1)) (s : S _⦋n⦌) : S _⦋p⦌ :=
      S.map (SimplexCategory.subinterval 0 p (by lia)).op s
    let back {S : SSet.{v}} {n : ℕ} (p : Fin (n + 1)) (s : S _⦋n⦌) : S _⦋n - p⦌ :=
      S.map (SimplexCategory.subinterval p (n - p) (by lia)).op s
    ∀ (T : C → C → ChainComplex AddCommGrpCat.{v} ℕ)
      (i : ∀ (X Y : C) (n : ℕ), (T X Y).X n →+ (Map X Y).X (n : ℤ)),
      (∀ X Y : C, IsTrunc (fun p q => (Map X Y).d p q) (T X Y) (i X Y)) →
    ∀ [Category.{v} C] [SimplicialCategory C]
      (θ : ∀ X Y : C, (X ⟶[SSet.{v}] Y) ≅ U.obj (DK.obj (T X Y))),
      let chain {X Y : C} {n : ℕ} (s : (X ⟶[SSet.{v}] Y) _⦋n⦌) : (Map X Y).X (n : ℤ) :=
        i X Y n (top ((θ X Y).hom.app (.op ⦋n⦌) s))
      (∀ (X : C) (z : (𝟙_ SSet.{v}) _⦋0⦌), chain ((eId SSet.{v} X).app (.op ⦋0⦌) z) = one X) →
      (∀ (X : C) (n : ℕ) (z : (𝟙_ SSet.{v}) _⦋n + 1⦌),
        chain ((eId SSet.{v} X).app (.op ⦋n + 1⦌) z) = 0) →
      (∀ (X Y Z : C) (n : ℕ) (f : (X ⟶[SSet.{v}] Y) _⦋n⦌) (g : (Y ⟶[SSet.{v}] Z) _⦋n⦌),
        chain ((eComp SSet.{v} X Y Z).app (.op ⦋n⦌) (f, g)) =
          ∑ p : Fin (n + 1), comp (by lia : ((p : ℕ) : ℤ) + (n - p : ℕ) = n)
            (chain (front p g)) (chain (back p f))) →
      let J (n : ℕ) : Type v := ULift.{v} (Fin (n + 1))
      let τ {n m : ℕ} {a b : Fin (n + 1)} (c : Fin m → Fin (n + 1))
          (h : ∀ j, a < c j ∧ c j < b) (hab : a < b) (σ : Equiv.Perm (Fin m)) :
          (mk (⟨a⟩ : J n) ⟶[SSet.{v}] mk (⟨b⟩ : J n)) _⦋m⦌ :=
        ({ obj := fun r =>
              { I := {x | x.down = a ∨ x.down = b ∨ ∃ j, j.castSucc < r ∧ x.down = c (σ j)}
                left := Or.inl rfl
                right := Or.inr (Or.inl rfl)
                left_le := fun x hx => show a ≤ x.down by
                  rcases hx with hx | hx | ⟨j, -, hx⟩ <;> grind
                le_right := fun x hx => show x.down ≤ b by
                  rcases hx with hx | hx | ⟨j, -, hx⟩ <;> grind }
           map := fun f => ⟨⟨⟨by
              rintro x (h | h | ⟨j, h, h'⟩)
              exacts [Or.inl h, Or.inr (Or.inl h),
                Or.inr (Or.inr ⟨j, h.trans_le (leOfHom f), h'⟩)]⟩⟩⟩ } :
          ComposableArrows (Path (⟨a⟩ : J n) ⟨b⟩) m)
      let IsComparison (Θ : SimplicialNerve C ⟶ N) : Prop :=
        ∀ (n : ℕ) (F : (SimplicialNerve C) _⦋n⦌),
          let X (j : Fin (n + 1)) : C := EnrichedFunctor.obj F (mk ⟨j⟩)
          ∃ f : ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)} {m : ℤ},
              IsSub I a b m → (Map (X a) (X b)).X m,
            (e n (Θ.app (.op ⦋n⦌) F)).1 = ⟨X, f⟩ ∧
            ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℕ) (h : IsSub I a b m)
              (c : Fin m → Fin (n + 1)) (hc : ∀ j, a < c j ∧ c j < b),
              StrictAnti c → I = {a, b} ∪ univ.image c →
                f I h = ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) •
                  chain ((EnrichedFunctor.map F (mk ⟨a⟩) (mk ⟨b⟩)).app (.op ⦋m⦌)
                    (τ c hc h.2.2.1 σ))
      SSet.Quasicategory (SimplicialNerve C) ∧ SSet.Quasicategory N ∧
      (∃! Θ, IsComparison Θ) ∧
      ∀ Θ, IsComparison Θ → ∀ n ≤ 2, Function.Bijective (Θ.app (.op ⦋n⦌))

end HASpec
