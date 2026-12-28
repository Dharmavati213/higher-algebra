module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Definition 1.3.2.7. Let `A` be an abelian category with enough projective
objects. The derived ∞-category of `A` is the differential graded nerve of the category of right
bounded chain complexes in `Aproj`, the full subcategory of projective objects.

Chain complexes are indexed by all integers and their differentials lower the degree by one.
`ChMinus` is Notation 1.3.2.6 for `Aproj`: the complexes whose terms are zero objects in all
sufficiently negative degrees. The differential graded nerve is written out as in Remark 1.3.2.2,
here for the full subcategory of the complexes over a preadditive category `B` with a property `Q`.
* `Map M N p` is the product over all integers `k` of the groups `M.X k ⟶ N.X (k + p)`, and `d` is
  the printed differential, `d` after `f` minus `(-1) ^ p` times `f` after `d`. This is Definition
  1.3.2.1. The maps `XIsoOfEq` identify `N.X a` with `N.X b` for `a = b`.
* `comp h g f` is `g` after `f`, with a proof `h` that the degrees add up.
* `IsSub I a b m` says that the subset `I` of `[n]` has least element `a`, greatest element `b` and
  `m` elements between them, with `a < b`.
* `Fam Q n` consists of the families `x` of complexes `x.1 i` in `Q` for `i` in `[n]` and of
  elements `x.2 I h` of `Map (x.1 a) (x.1 b) m`, the printed `f_I`.
* `Eqn x` is equation (1.1) of Construction 1.3.1.6. If `i` is the printed `i_j`, then exactly `j`
  elements of `I` are greater than `i`.
* `op α x` is the printed action of a monotone map `α`. The element for `J` is that of the image of
  `J` if `α` is injective on `J`. It is the identity if `J` has two elements with the same image.
  Otherwise it is zero.
* `NerveData Q N` consists of bijections from the simplices of `N` to the families with `Eqn`, such
  that the operators of `N` are given by `op`. So it says that `N` is the differential graded nerve
  of the complexes in `Q`.

A derived ∞-category of `A` is an `N` with `NerveData ChMinus N`. The claims are as follows.
* It exists, and it is an ∞-category. Its vertices correspond to the right bounded complexes of
  projective objects.
* It is unique up to a unique isomorphism that is compatible with the data.
* It is a full subcategory of the ∞-category of all chain complexes in `A`, the differential graded
  nerve of `Ch(A)`. The inclusion `j` keeps the complexes and the elements `f_I`. Its image consists
  of the simplices whose vertices are right bounded complexes with projective terms.

The source only gives the definition. The claims show that it is meaningful and determines the
∞-category. -/
def derivedInfinityCategory : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [EnoughProjectives A],
    let Map {B : Type u} [Category.{v} B] [Preadditive B] (M N : ChainComplex B ℤ) (p : ℤ) :
        Type v := ∀ k : ℤ, M.X k ⟶ N.X (k + p)
    let d {B : Type u} [Category.{v} B] [Preadditive B] {M N : ChainComplex B ℤ} {p q : ℤ}
        (h : p = q + 1) (f : Map M N p) : Map M N q := fun k => f k ≫ N.d (k + p) (k + q) -
      p.negOnePow • M.d k (k - 1) ≫ f (k - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let comp {B : Type u} [Category.{v} B] [Preadditive B] {M N P : ChainComplex B ℤ} {p q r : ℤ}
        (h : p + q = r) (g : Map N P p) (f : Map M N q) : Map M P r :=
      fun k => f k ≫ g (k + q) ≫ (P.XIsoOfEq (by lia)).hom
    let IsSub {n : ℕ} (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : Prop :=
      a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) ∧ #I = m + 2
    let Fam {B : Type u} [Category.{v} B] [Preadditive B] (Q : ObjectProperty (ChainComplex B ℤ))
        (n : ℕ) : Type (max u v) :=
      Σ M : Fin (n + 1) → Q.FullSubcategory, ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)}
        {m : ℤ}, IsSub I a b m → ∀ k : ℤ, (M a).obj.X k ⟶ (M b).obj.X (k + m)
    let Eqn {B : Type u} [Category.{v} B] [Preadditive B] {Q : ObjectProperty (ChainComplex B ℤ)}
        {n : ℕ} (x : Fam Q n) : Prop :=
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
    let op {B : Type u} [Category.{v} B] [Preadditive B] {Q : ObjectProperty (ChainComplex B ℤ)}
        {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam Q n) : Fam Q m :=
      ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
        open Classical in
        if hα : Set.InjOn α J then
          x.2 (J.image α) (by
            grind [card_image_of_injOn, Set.InjOn, α.monotone h.2.2.1.le, OrderHom.monotone,
              Monotone] : IsSub _ (α a) (α b) q)
        else if hJ : #J = 2 ∧ α a = α b then fun k =>
          eqToHom (by simp only [hJ.2, show q = 0 by grind, add_zero])
        else 0⟩
    let NerveData {B : Type u} [Category.{v} B] [Preadditive B]
        (Q : ObjectProperty (ChainComplex B ℤ)) (N : SSet.{max u v}) : Type (max u v) :=
      {e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam Q n // Eqn x} //
        ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
          (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1}
    let ChMinus : ObjectProperty (ChainComplex (isProjective A).FullSubcategory ℤ) := fun M =>
      ∀ᶠ n : ℤ in Filter.atBot, IsZero (M.X n)
    let ChAll : ObjectProperty (ChainComplex A ℤ) := fun _ => True
    let incl := (isProjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)
    (∃ N : SSet.{max u v}, Nonempty (NerveData ChMinus N)) ∧
    ∀ (N : SSet.{max u v}) (e : NerveData ChMinus N),
      N.Quasicategory ∧
      Function.Bijective (fun s : N _⦋0⦌ => (e.1 0 s).1.1 0) ∧
      (∀ (N' : SSet.{max u v}) (e' : NerveData ChMinus N'),
        ∃! Φ : N ≅ N', ∀ (n : ℕ) (s : N _⦋n⦌), e'.1 n (Φ.hom.app (.op ⦋n⦌) s) = e.1 n s) ∧
      ∀ (N' : SSet.{max u v}) (e' : NerveData ChAll N'),
        ∃ j : N ⟶ N', Mono j ∧
          (∀ (n : ℕ) (s : N _⦋n⦌), (e'.1 n (j.app (.op ⦋n⦌) s)).1 =
            ⟨fun i => ⟨incl.obj ((e.1 n s).1.1 i).obj, trivial⟩,
              fun I _ _ _ h k => ((e.1 n s).1.2 I h k).hom⟩) ∧
          ∀ (n : ℕ) (t : N' _⦋n⦌), (∃ s, j.app (.op ⦋n⦌) s = t) ↔
            ∀ i, (∀ᶠ k : ℤ in Filter.atBot, IsZero (((e'.1 n t).1.1 i).obj.X k)) ∧
              ∀ k : ℤ, Projective (((e'.1 n t).1.1 i).obj.X k)

end HASpec
