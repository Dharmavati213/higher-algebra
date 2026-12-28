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

/-- Higher Algebra, Example 1.3.1.8. Let `C`, `Map`, `comp`, `one` be a differential graded category
over a commutative ring `k`, written as in Definition 1.3.1.1. Thus `comp h g f` is the composite of
`g` and `f`, with a proof `h` that the degrees add up. The source takes the integers for `k`.

`IsSub`, `Fam`, `Eqn` and `op` are the text of Construction 1.3.1.6. An element `x` of `Fam n` with
`Eqn x` consists of the objects `x.1 i` and of the elements `x.2 I h` for the subsets `I` of `[n]`
with at least two elements. `N` is any simplicial set with bijections `e` that identify its
simplices and operators with these data. It exists by Construction 1.3.1.6.

The functions `vertex`, `edge` and `triangle` read off the data of a simplex of dimension `0`, `1`
and `2`. In the last case these are `X`, `Y`, `Z`, then `f`, `g`, `h` for the subsets `{0, 1}`,
`{1, 2}`, `{0, 2}`, and `z` for `{0, 1, 2}`.
* `vertex` is a bijection from the `0`-simplices to the objects of `C`.
* `edge` is a bijection from the `1`-simplices to the triples `X`, `Y`, `f` with `d f = 0`.
* `triangle` is a bijection from the `2`-simplices to the systems `X`, `Y`, `Z`, `f`, `g`, `h`, `z`
  with `d f = d g = d h = 0` and `d z = (g ∘ f) - h`.

The last two clauses are not in the source. They fix the directions: `f` starts at the face
`δ 1` and ends at the face `δ 0`, and the faces `δ 2`, `δ 0`, `δ 1` of a triangle are `f`, `g`,
`h`. -/
def dgNerveLowSimplices : Prop :=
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
      let vertex (s : N _⦋0⦌) : C := (e 0 s).1.1 0
      let edge (s : N _⦋1⦌) : Σ X Y : C, (Map X Y).X 0 :=
        let x := (e 1 s).1
        ⟨x.1 0, x.1 1, x.2 {0, 1} (by simp [IsSub])⟩
      let triangle (s : N _⦋2⦌) :
          Σ X Y Z : C, (Map X Y).X 0 × (Map Y Z).X 0 × (Map X Z).X 0 × (Map X Z).X 1 :=
        let x := (e 2 s).1
        ⟨x.1 0, x.1 1, x.1 2, x.2 {0, 1} (by simp [IsSub]), x.2 {1, 2} (by simp [IsSub]),
          x.2 {0, 2} (by simp [IsSub]), x.2 {0, 1, 2} (by simp [IsSub])⟩
      Function.Bijective vertex ∧
      (Function.Injective edge ∧
        ∀ (X Y : C) (f : (Map X Y).X 0),
          (∃ s, edge s = ⟨X, Y, f⟩) ↔ (Map X Y).d 0 (-1) f = 0) ∧
      (Function.Injective triangle ∧
        ∀ (X Y Z : C) (f : (Map X Y).X 0) (g : (Map Y Z).X 0) (h : (Map X Z).X 0)
          (z : (Map X Z).X 1),
          (∃ s, triangle s = ⟨X, Y, Z, f, g, h, z⟩) ↔
            (Map X Y).d 0 (-1) f = 0 ∧ (Map Y Z).d 0 (-1) g = 0 ∧ (Map X Z).d 0 (-1) h = 0 ∧
              (Map X Z).d 1 0 z = comp (add_zero 0) g f - h) ∧
      (∀ (s : N _⦋1⦌) (X Y : C) (f : (Map X Y).X 0), edge s = ⟨X, Y, f⟩ →
        vertex (N.δ 1 s) = X ∧ vertex (N.δ 0 s) = Y) ∧
      ∀ (s : N _⦋2⦌) (X Y Z : C) (f : (Map X Y).X 0) (g : (Map Y Z).X 0) (h : (Map X Z).X 0)
        (z : (Map X Z).X 1), triangle s = ⟨X, Y, Z, f, g, h, z⟩ →
          edge (N.δ 2 s) = ⟨X, Y, f⟩ ∧ edge (N.δ 0 s) = ⟨Y, Z, g⟩ ∧ edge (N.δ 1 s) = ⟨X, Z, h⟩

end HASpec
