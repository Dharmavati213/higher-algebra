module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

@[expose] public section

open CategoryTheory Finset
open scoped Simplicial

universe w v u

namespace HASpec

/-- Higher Algebra, Construction 1.3.1.6. Let `C`, `Map`, `comp`, `one` be a differential graded
category over a commutative ring `k`, written as in Definition 1.3.1.1. Thus `comp h g f` is the
composite of `g` and `f`, with a proof `h` that the degrees add up. The source takes the integers
for `k`.

The printed data are as follows.
* `IsSub I a b m` says that the subset `I` of `[n]` has least element `a`, greatest element `b` and
  `m` elements between them, with `a < b`. So `a`, `b` are the printed `i₋`, `i₊`, and `m ≥ 0`.
* `Fam n` consists of the families `x` with objects `x.1 i`, the printed `X_i`, and with elements
  `x.2 I h` of degree `m` in `Map (x.1 a) (x.1 b)`, the printed `f_I`.
* `Eqn x` is equation (1.1). The sum is over the elements `i` strictly between `a` and `b`. If `i`
  is the printed `i_j`, then exactly `j` elements of `I` are greater than `i`, which gives the sign.
  The term is `f_{I - {i}}` minus the composite of `f` on the elements `≥ i` with `f` on the
  elements `≤ i`.
* `op α x` is the printed action of a monotone map `α` from `[m]` to `[n]`. Its element for `J` is
  the element of `x` for the image of `J` if `α` is injective on `J`. It is the identity of `X_i` if
  `J` has two elements and both go to `i`. It is zero in all other cases. The `cast` only replaces
  the object `X_(α b)` by the equal object `X_(α a)` and the degree by `0`.

The construction asserts that this is a simplicial set. The statement says that `op α` preserves
equation (1.1) and that `op` is compatible with identities and composites. The last clause gives
a simplicial set `N` with bijections `e` from its `n`-simplices to the families with (1.1), such
that the operators of `N` are given by `op`. Later items use a pair `N`, `e` with this property
as the differential graded nerve. -/
def dgNerve : Prop :=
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
    (∀ (m n : ℕ) (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam n), Eqn x → Eqn (op α x)) ∧
    (∀ (n : ℕ) (x : Fam n), op OrderHom.id x = x) ∧
    (∀ (l m n : ℕ) (β : Fin (l + 1) →o Fin (m + 1)) (α : Fin (m + 1) →o Fin (n + 1))
      (x : Fam n), op (α.comp β) x = op β (op α x)) ∧
    ∃ (N : SSet.{max w v}) (e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam n // Eqn x}),
      ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
        (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1

end HASpec
