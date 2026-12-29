module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.CartesianExponentials
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset MonoidalClosed HigherToposTheory
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Theorem 1.3.3.8 (p. 101). Let `A` be an abelian category with enough
projective objects and `Aproj` the full subcategory of projective objects. Let `C` be an ∞-category
which has geometric realizations of simplicial objects.
(1) Restriction to `Aproj` is an equivalence to `Fun(N(Aproj), C)` from the full subcategory of
`Fun(D⁻≥0(A), C)` on the functors that preserve geometric realizations.
(2) Such a functor preserves finite coproducts exactly when its restriction to `Aproj` does.

**The connective derived ∞-category.** The derived ∞-category is Definition 1.3.2.7, with the same
text for `Map`, `d`, `comp`, `IsSub`, `Fam`, `Eqn`, `op`, `NerveData` and `ChMinus`. So `N` with
`NerveData ChMinus N` is the differential graded nerve of the right bounded complexes in `Aproj`,
the full subcategory of projective objects. By Definition 1.3.2.7 there is such an `N`, and it is
unique up to isomorphism. `cx x` is the complex in `A` at a vertex `x`. `connective` is `D⁻≥0(A)`,
the full subcategory of `N` on the complexes with zero homology in negative degrees, as in
Proposition 1.3.2.19.

**The restriction.** The source views the nerve of `Aproj` as a subcategory of `D⁻≥0(A)` and does
not give the inclusion here. It is the functor `j` with `DegreeZero j`. An object `P` goes to the
complex with `P` in degree zero and zero objects elsewhere. For a chain of maps, the element `f_I`
for `I = {a < b}` is the composite map from the object `a` to the object `b`, in degree zero, and
the elements `f_I` for larger `I` are zero. The first clause says that there is exactly one such
`j`. The printed restriction functor is `(pre j).app C`, here on the full subcategory `functors`.

**Colimits.** A geometric realization is a colimit of a diagram on `Δop`, the nerve of the opposite
of the simplex category. `AsSmall` moves this category to the universe of `N` and does not change
its objects and maps. `Admits Δop C` says that every simplicial object of `C` has a colimit cone.
This is the only assumption on `C`. In particular, `C` need not have finite coproducts.
`Preserves K F` says that `F` takes every colimit cone over `K` to a colimit cone. The source does
not say in this theorem that `D⁻≥0(A)` has geometric realizations. The statement does not need it
and does not claim it. It asks that every colimit cone over `Δop` in `D⁻≥0(A)` is preserved. By
Proposition 1.3.3.16 and Lemma 1.3.3.11 every simplicial object of `D⁻≥0(A)` does have one. A finite
coproduct is a colimit over the nerve of a finite discrete category. The empty one is included, so
initial objects are preserved. In (2) the finite coproducts of `Aproj` are formed in `Aproj`.

`C` has the universe level of `D⁻(A)`. The universe levels of `A` are independent. -/
def connectiveDerivedUniversalProperty : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [EnoughProjectives A],
    have : (isProjective A).ContainsZero := ⟨_, isZero_zero A, Projective.zero_projective⟩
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
      ∀ᶠ n : ℤ in Filter.atBot, Limits.IsZero (M.X n)
    let incl := (isProjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)
    let diagram {K C : SSet.{max u v}} (X : ((ihom K).obj C).HomotopyCategory) : K ⟶ C :=
      (SSet.functionSpaceVertexEquiv K C).symm (SSet.HomotopyCategory.objEquiv X)
    let Δop : SSet.{max u v} := nerve (AsSmall.{max u v} SimplexCategoryᵒᵖ)
    let Admits (K C : SSet.{max u v}) : Prop := ∀ p : K ⟶ C,
      ∃ c : simplicialJoin K (Δ[0] : SSet.{max u v}) ⟶ C, simplicialJoinInl K Δ[0] ≫ c = p ∧
        IsColimitDiagram c
    let Preserves (K : SSet.{max u v}) {C D : SSet.{max u v}} (F : C ⟶ D) : Prop :=
      ∀ c : simplicialJoin K (Δ[0] : SSet.{max u v}) ⟶ C,
        IsColimitDiagram c → IsColimitDiagram (c ≫ F)
    let PreservesCoproducts {C D : SSet.{max u v}} (F : C ⟶ D) : Prop :=
      ∀ (J : Type (max u v)) [Finite J], Preserves (nerve (Discrete J)) F
    ∀ (N : SSet.{max u v}) (e : NerveData ChMinus N),
      let cx (x : N _⦋0⦌) : ChainComplex A ℤ := incl.obj ((e.1 0 x).1.1 0).obj
      let geZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ n < 0, Limits.IsZero ((cx x).homology n)
      let inZero {n : ℕ} (s : (nerve (isProjective A).FullSubcategory) _⦋n⦌) : Fam ChMinus n :=
        ⟨fun i => ⟨(HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj (s.obj i),
            Filter.eventually_atBot.2 ⟨-1, fun _ h =>
              HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)⟩⟩,
          fun I {a b m} h k => if hm : m = 0 then
            ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).map
              (s.map (homOfLE h.2.2.1.le))).f k ≫ (HomologicalComplex.XIsoOfEq _ (by lia)).hom
            else 0⟩
      let connective : N.Subcomplex := fullSubcategory N geZero
      let DegreeZero (j : nerve (isProjective A).FullSubcategory ⟶ connective) : Prop :=
        ∀ (n : ℕ) (s : (nerve (isProjective A).FullSubcategory) _⦋n⦌),
          (e.1 n (j.app (.op ⦋n⦌) s).1).1 = inZero s
      (∃! j, DegreeZero j) ∧
      ∀ (C : SSet.{max u v}) [C.Quasicategory], Admits Δop C →
        let functors : ((ihom (connective : SSet.{max u v})).obj C).Subcomplex :=
          fullSubcategory _ fun X => Preserves Δop (diagram X)
        ∀ j, DegreeZero j →
          SSet.categoricalEquivalences (functors.ι ≫ (pre j).app C) ∧
          ∀ F : (connective : SSet.{max u v}) ⟶ C, Preserves Δop F →
            (PreservesCoproducts F ↔ PreservesCoproducts (j ≫ F))

end HASpec
