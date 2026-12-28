module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset
open scoped Simplicial

universe w v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.2.9. The homotopy category of the derived ∞-category `D⁻(A)` of an
abelian category `A` with enough projective objects.

The derived ∞-category is Definition 1.3.2.7. It is the differential graded nerve of the category of
right bounded chain complexes in `Aproj`, the full subcategory of projective objects. Chain
complexes are indexed by all integers and their differentials lower the degree by one. `ChMinus`
consists of the complexes whose terms are zero objects in all sufficiently negative degrees. The
differential graded nerve is written out as in Remark 1.3.2.2, here for the full subcategory of the
complexes over a preadditive category `B` with a property `Q`.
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
* `strict F` is the family of a chain `F` of maps of complexes. Its elements are the composites in
  `F` for sets with two elements and zero for larger sets.
* `NerveData Q N` consists of bijections from the simplices of `N` to the families with `Eqn`, such
  that the operators of `N` are given by `op`. So it says that `N` is the differential graded nerve
  of the complexes in `Q`.

Let `N` be the derived ∞-category. Its edges from `x` to `y` correspond to the chain maps between
the two complexes, by `φ`. The claims are as follows.
* A functor `F` identifies the homotopy category of `N` with a full subcategory of the category of
  chain complexes in `Aproj` and chain homotopy classes of chain maps. It is fully faithful and
  injective on objects, and its image consists of the right bounded complexes. The morphism of an
  edge goes to the homotopy class of its chain map. An equality of arrows also says that the source
  and the target agree.
* A functor `G` identifies the homotopy category of `N` with the right bounded part of the derived
  category of `A`. It is fully faithful and sends an edge to the image of its chain map in the
  derived category. Its essential image consists of the objects whose homology vanishes in all
  sufficiently negative degrees. These are also the objects given by right bounded complexes of
  arbitrary objects of `A`.

Mathlib's derived category is the localization of the category of cochain complexes at the
quasi-isomorphisms. `regrade` turns a chain complex into a cochain complex by `n ↦ -n`. So right
bounded complexes have cohomology in degrees that are bounded above. -/
def derivedHomotopyCategory : Prop :=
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
    let strict {B : Type u} [Category.{v} B] [Preadditive B]
        {Q : ObjectProperty (ChainComplex B ℤ)} {n : ℕ}
        (F : ComposableArrows Q.FullSubcategory n) : Fam Q n :=
      ⟨F.obj, fun I {a b} {m} h k =>
        if hI : #I = 2 then
          (F.map (homOfLE h.2.2.1.le)).hom.f k ≫ ((F.obj b).obj.XIsoOfEq (by grind)).hom
        else 0⟩
    let NerveData {B : Type u} [Category.{v} B] [Preadditive B]
        (Q : ObjectProperty (ChainComplex B ℤ)) (N : SSet.{max u v}) : Type (max u v) :=
      {e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam Q n // Eqn x} //
        ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
          (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1}
    let ChMinus : ObjectProperty (ChainComplex (isProjective A).FullSubcategory ℤ) := fun M =>
      ∀ᶠ n : ℤ in Filter.atBot, IsZero (M.X n)
    let homotopyClasses := HomotopyCategory.quotient (isProjective A).FullSubcategory
      (ComplexShape.down ℤ)
    let incl := (isProjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)
    let regrade := (ChainComplex.cochainComplexEquivalence A).functor
    ∀ (N : SSet.{max u v}) (e : NerveData ChMinus N),
      ∃ φ : ∀ x y : N _⦋0⦌, N.Edge x y ≃ ((e.1 0 x).1.1 0 ⟶ (e.1 0 y).1.1 0),
        (∀ (x y : N _⦋0⦌) (E : N.Edge x y),
          (e.1 1 E.edge).1 = strict (ComposableArrows.mk₁ (φ x y E))) ∧
        (∃ F : N.HomotopyCategory ⥤
            HomotopyCategory (isProjective A).FullSubcategory (ComplexShape.down ℤ),
          F.Full ∧ F.Faithful ∧ Function.Injective F.obj ∧
          (∀ M, (∃ x, F.obj x = homotopyClasses.obj M) ↔ ChMinus M) ∧
          ∀ (x y : N _⦋0⦌) (E : N.Edge x y),
            Arrow.mk (F.map (SSet.HomotopyCategory.homMk E)) =
              Arrow.mk (homotopyClasses.map (φ x y E).hom)) ∧
        ∀ [HasDerivedCategory.{w} A], ∃ G : N.HomotopyCategory ⥤ DerivedCategory A,
          G.Full ∧ G.Faithful ∧
          (∀ X : DerivedCategory A, (G.essImage X ↔
              ∀ᶠ n : ℤ in Filter.atTop, IsZero ((DerivedCategory.homologyFunctor A n).obj X)) ∧
            (G.essImage X ↔ ∃ M : ChainComplex A ℤ, (∀ᶠ n : ℤ in Filter.atBot, IsZero (M.X n)) ∧
              Nonempty (DerivedCategory.Q.obj (regrade.obj M) ≅ X))) ∧
          ∀ (x y : N _⦋0⦌) (E : N.Edge x y),
            Arrow.mk (G.map (SSet.HomotopyCategory.homMk E)) =
              Arrow.mk (DerivedCategory.Q.map (regrade.map (incl.map (φ x y E).hom)))

end HASpec
