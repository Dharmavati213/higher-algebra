module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.2.2. The ∞-category of chain complexes in an additive category `A`.

Chain complexes are indexed by all integers and their differentials lower the degree by one.
Additivity of `A` is read as a `Preadditive` structure and finite biproducts.
The differential graded category of chain complexes is written out as follows, and Construction
1.3.1.6 is applied to it.
* `Map M N p` is the product over all integers `k` of the groups `M.X k ⟶ N.X (k + p)`, and `d` is
  the printed differential, `d` after `f` minus `(-1) ^ p` times `f` after `d`. This is Definition
  1.3.2.1. The maps `XIsoOfEq` identify `N.X a` with `N.X b` for `a = b`.
* `comp h g f` is `g` after `f`, with a proof `h` that the degrees add up.
* `IsSub I a b m` says that the subset `I` of `[n]` has least element `a`, greatest element `b` and
  `m` elements between them, with `a < b`.
* `Fam n` consists of the families `x` of complexes `x.1 i` for `i` in `[n]` and of elements
  `x.2 I h` of `Map (x.1 a) (x.1 b) m`, the printed `f_I`.
* `Eqn x` is equation (1.1) of Construction 1.3.1.6. If `i` is the printed `i_j`, then exactly `j`
  elements of `I` are greater than `i`.
* `op α x` is the printed action of a monotone map `α`. The element for `J` is that of the image of
  `J` if `α` is injective on `J`. It is the identity if `J` has two elements with the same image.
  Otherwise it is zero.
* `strict F` is the family of a chain `F` of maps of complexes. Its elements are the composites in
  `F` for sets with two elements and zero for larger sets.

The differential graded nerve is a simplicial set `N` with bijections `e` from its simplices to the
families with `Eqn`, such that the operators of `N` are given by `op`. The claims are as follows.
* Such a pair `N`, `e` exists. This is Construction 1.3.1.6 for this case.
* Every such `N` is an ∞-category. Its vertices correspond to the chain complexes.
* The edges from `x` to `y` correspond to the chain maps between the two complexes.
* Two edges `E`, `E'` with chain maps `f`, `g` are homotopic if and only if there are maps
  `h n : M.X n ⟶ M'.X (n + 1)` with `d ∘ h n + h (n - 1) ∘ d = f n - g n` for all `n`. Homotopic
  means that there is a `2`-simplex with the faces `E`, the identity of `y`, and `E'`, on the pairs
  of vertices `01`, `12` and `02`. This is the usual definition in an ∞-category. -/
def complexesInfinityCategory : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
    let Map (M N : ChainComplex A ℤ) (p : ℤ) : Type v := ∀ k : ℤ, M.X k ⟶ N.X (k + p)
    let d {M N : ChainComplex A ℤ} {p q : ℤ} (h : p = q + 1) (f : Map M N p) : Map M N q :=
      fun k => f k ≫ N.d (k + p) (k + q) -
        p.negOnePow • M.d k (k - 1) ≫ f (k - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let comp {M N P : ChainComplex A ℤ} {p q r : ℤ} (h : p + q = r) (g : Map N P p)
        (f : Map M N q) : Map M P r := fun k => f k ≫ g (k + q) ≫ (P.XIsoOfEq (by lia)).hom
    let IsSub {n : ℕ} (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : Prop :=
      a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) ∧ #I = m + 2
    let Fam (n : ℕ) : Type (max u v) :=
      Σ M : Fin (n + 1) → ChainComplex A ℤ, ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)}
        {m : ℤ}, IsSub I a b m → ∀ k : ℤ, (M a).X k ⟶ (M b).X (k + m)
    let Eqn {n : ℕ} (x : Fam n) : Prop :=
      ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (h : IsSub I a b m) (k : ℤ),
        d (by lia : m = m - 1 + 1) (x.2 I h) k =
          ∑ i : {i // i ∈ I ∧ a < i ∧ i < b}, (-1 : ℤ) ^ #(I.filter (i.1 < ·)) •
            (x.2 (I.erase i) (by grind : IsSub _ a b (m - 1)) k -
              comp (by
                  grind [card_union_add_card_inter,
                    show I.filter (i.1 ≤ ·) ∪ I.filter (· ≤ i.1) = I by grind,
                    show I.filter (i.1 ≤ ·) ∩ I.filter (· ≤ i.1) = {i.1} by grind] :
                  (#(I.filter (i.1 ≤ ·)) - 2 : ℤ) + (#(I.filter (· ≤ i.1)) - 2) = m - 1)
                (x.2 (I.filter (i.1 ≤ ·)) (by grind : IsSub _ i b _))
                (x.2 (I.filter (· ≤ i.1)) (by grind : IsSub _ a i _)) k)
    let op {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam n) : Fam m :=
      ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
        open Classical in
        if hα : Set.InjOn α J then
          x.2 (J.image α) (by
            grind [card_image_of_injOn, Set.InjOn, α.monotone h.2.2.1.le, OrderHom.monotone,
              Monotone] : IsSub _ (α a) (α b) q)
        else if hJ : #J = 2 ∧ α a = α b then fun k =>
          eqToHom (by simp only [hJ.2, show q = 0 by grind, add_zero])
        else 0⟩
    let strict {n : ℕ} (F : ComposableArrows (ChainComplex A ℤ) n) : Fam n :=
      ⟨F.obj, fun I {a b} {m} h k =>
        if hI : #I = 2 then
          (F.map (homOfLE h.2.2.1.le)).f k ≫ ((F.obj b).XIsoOfEq (by grind)).hom
        else 0⟩
    (∃ (N : SSet.{max u v}) (e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam n // Eqn x}),
      ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
        (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1) ∧
    ∀ (N : SSet.{max u v}) (e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam n // Eqn x}),
      (∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
        (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1) →
      SSet.Quasicategory N ∧
      Function.Bijective (fun s : N _⦋0⦌ => (e 0 s).1.1 0) ∧
      ∀ x y : N _⦋0⦌, ∃ φ : N.Edge x y ≃ ((e 0 x).1.1 0 ⟶ (e 0 y).1.1 0),
        (∀ E : N.Edge x y, (e 1 E.edge).1 = strict (ComposableArrows.mk₁ (φ E))) ∧
        ∀ E E' : N.Edge x y, Nonempty (E.CompStruct (.id y) E') ↔
          ∃ h : ∀ n : ℤ, ((e 0 x).1.1 0).X n ⟶ ((e 0 y).1.1 0).X (n + 1), ∀ n : ℤ,
            h n ≫ ((e 0 y).1.1 0).d (n + 1) n +
              ((e 0 x).1.1 0).d n (n - 1) ≫ h (n - 1) ≫
                (((e 0 y).1.1 0).XIsoOfEq (sub_add_cancel n 1)).hom =
              (φ E).f n - (φ E').f n

end HASpec
