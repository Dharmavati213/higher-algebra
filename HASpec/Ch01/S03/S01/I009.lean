module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

@[expose] public section

open CategoryTheory Finset
open scoped Simplicial

universe w v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.1.9. Let `C`, `Map`, `comp`, `one` be a differential graded category
over a commutative ring `k`, written as in Definition 1.3.1.1. Thus `comp h g f` is the composite of
`g` and `f`, with a proof `h` that the degrees add up. The source takes the integers for `k`.

`IsSub`, `Fam`, `Eqn` and `op` are the text of Construction 1.3.1.6. An element `x` of `Fam n` with
`Eqn x` consists of the objects `x.1 i` and of the elements `x.2 I h` for the subsets `I` of `[n]`
with at least two elements. `N` is any simplicial set with bijections `e` that identify its
simplices and operators with these data. It exists by Construction 1.3.1.6.

The underlying ordinary category of Remark 1.3.1.4 is a category structure on `C` with bijections
`u` from the morphisms `X ⟶ Y` to the elements `f` of degree `0` with `d f = 0`. These send
identities and composites to those of the differential graded category. Mathlib writes the composite
of `g` and `f` as `f ≫ g`.
* The simplices of `N` with `f_I = 0` for all `I` with more than two elements form a simplicial
  subset `A`.
* The nerve of the ordinary category is isomorphic to `A`. The isomorphism `φ` sends a chain `F` of
  morphisms to the family with objects `F.obj i`, with the morphism `F.map` from `a` to `b` for
  `I = {a, b}` and with zero for larger `I`. The `cast` only replaces the degree `m` by `0`.
* The resulting map from the nerve to `N` is bijective on `n`-simplices for `n ≤ 1`. -/
def dgNerveOrdinary : Prop :=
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
      ∀ [Category.{v} C]
        (u : ∀ {X Y : C}, (X ⟶ Y) ≃ {f : (Map X Y).X 0 // (Map X Y).d 0 (-1) f = 0}),
        (∀ X : C, (u (𝟙 X)).1 = one X) →
        (∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z),
          (u (f ≫ g)).1 = comp (add_zero 0) (u g).1 (u f).1) →
        ∃ A : N.Subcomplex,
          (∀ (n : ℕ) (s : N _⦋n⦌), s ∈ A.obj (.op ⦋n⦌) ↔
            ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (h : IsSub I a b m),
              2 < #I → (e n s).1.2 I h = 0) ∧
          ∃ φ : nerve C ≅ A,
            (∀ (n : ℕ) (F : ComposableArrows C n),
              (e n (φ.hom.app (.op ⦋n⦌) F).1).1 = ⟨F.obj, fun I {a b} {m} h =>
                if hI : #I = 2 then cast (by grind) (u (F.map (homOfLE h.2.2.1.le))).1 else 0⟩) ∧
            ∀ n : ℕ, n ≤ 1 →
              Function.Bijective ((φ.hom ≫ A.ι).app (.op ⦋n⦌))

end HASpec
