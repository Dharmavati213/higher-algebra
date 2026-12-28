module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset MonoidalCategory MonoidalClosed HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Example 1.3.3.4 (p. 98). Let `A` and `B` be abelian categories with enough
projective objects. Every right exact functor `f` from `A` to `B` extends to a right t-exact functor
`F` from `D⁻(A)` to `D⁻(B)`. It is called the left derived functor of `f`.

The derived ∞-category is Definition 1.3.2.7, with the same text for `Map`, `d`, `comp`, `IsSub`,
`Fam`, `Eqn`, `op`, `NerveData` and `ChMinus`. So `N` with `NerveData (ChMinus B) N` is the
differential graded nerve of the right bounded complexes in `Bproj`. By Definition 1.3.2.7 there is
such an `N`, and it is unique up to isomorphism. `geZero` and `leZero` are the two halves of its
t-structure from Proposition 1.3.2.19, the complexes with no homology in negative degrees and those
with no homology in positive degrees. The same holds for `M` and `A`.

`IsHomology e n H` says that `H` is the homology in degree `n`, as a functor from the homotopy
category of the derived ∞-category. It sends the class of an edge with chain map `f` to `Hₙ(f)`. The
equality of `mk₁` also fixes the values on objects. The first clause says that there is exactly one
such functor for every `n`. For `n = 0` its restriction to the heart is the equivalence of
Proposition 1.3.2.19.

`D` is the heart of `D⁻(A)`. `E` is the class of functors in Theorem 1.3.3.2, the right t-exact
functors that carry projective objects of `A` into the heart of `D⁻(B)`. A projective object of `A`
is an object `Y` of the heart such that `H₀(Y)` is projective.

The functor `F` extends `f` if there is an isomorphism `H₀(F(Y)) ≅ f(H₀(Y))`, natural in `Y` in the
heart. `Extends F` is the type of these isomorphisms. In Theorem 1.3.3.2 the truncation `τ≤0 F(Y)`
appears. As `F(Y)` has no homology in negative degrees, `H₀(F(Y))` is the object of `B` that belongs
to this truncation. The functor `F` itself need not carry the heart into the heart.

The claims are as follows.
* There is an extension `F` in `E`. This is the printed claim. The source does not say here that `F`
  carries projective objects into the heart, but its functor comes from Theorem 1.3.3.2.
* The extension in `E` is unique up to unique isomorphism, compatible with the isomorphisms to `f`.
  This is an addition. It is Remark 1.3.3.3 for `C = D⁻(B)`, and it makes sense of the word `the` in
  the source. Without the condition on projective objects it can fail. For `B = A` nonzero and
  `f = 0`, both the zero functor and the suspension are right t-exact extensions.
* `Hₙ(F(Y))` is the classical left derived functor `Lₙ f` at `H₀(Y)`, naturally in `Y`, for every
  natural number `n`. This is an addition that justifies the printed name. `leftDerived` is
  Mathlib's definition with projective resolutions. A right exact functor is additive, so the
  assumption that `f` is additive always holds.

`TExact` is Definition 1.3.3.1. `R n` sends `F` to the functor `Y ↦ Hₙ(F(Y))` on the heart, and a
transformation to its components. The library functor `homotopyCategoryFunctionSpaceComparison`
sends a functor of ∞-categories to the functor on homotopy categories. `A` and `B` have the same
universe levels, so that their derived ∞-categories lie in one universe. -/
def leftDerivedFunctor : Prop :=
  ∀ (A B : Type u) [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B] [EnoughProjectives A]
    [EnoughProjectives B],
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
    let ChMinus (A : Type u) [Category.{v} A] [Abelian A] :
        ObjectProperty (ChainComplex (isProjective A).FullSubcategory ℤ) := fun M =>
      ∀ᶠ n : ℤ in Filter.atBot, Limits.IsZero (M.X n)
    let cx {A : Type u} [Category.{v} A] [Abelian A] {N : SSet.{max u v}}
        (e : NerveData (ChMinus A) N) {n : ℕ} (s : N _⦋n⦌) (i : Fin (n + 1)) : ChainComplex A ℤ :=
      ((isProjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)).obj ((e.1 n s).1.1 i).obj
    let geZero {A : Type u} [Category.{v} A] [Abelian A] {N : SSet.{max u v}}
        (e : NerveData (ChMinus A) N) : ObjectProperty N.HomotopyCategory := fun X =>
      ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ n < 0, Limits.IsZero ((cx e x 0).homology n)
    let leZero {A : Type u} [Category.{v} A] [Abelian A] {N : SSet.{max u v}}
        (e : NerveData (ChMinus A) N) : ObjectProperty N.HomotopyCategory := fun X =>
      ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ n > 0, Limits.IsZero ((cx e x 0).homology n)
    let IsMapOf {A : Type u} [Category.{v} A] [Abelian A] {N : SSet.{max u v}}
        (e : NerveData (ChMinus A) N) (t : N _⦋1⦌) (f : cx e t 0 ⟶ cx e t 1) : Prop :=
      ∀ k : ℤ, f.f k ≫ ((cx e t 1).XIsoOfEq (add_zero k).symm).hom =
        ((e.1 1 t).1.2 univ (by simp [IsSub, Fin.forall_fin_two] : IsSub univ 0 1 0) k).hom
    let IsHomology {A : Type u} [Category.{v} A] [Abelian A] {N : SSet.{max u v}}
        (e : NerveData (ChMinus A) N) (n : ℤ) (H : N.HomotopyCategory ⥤ A) : Prop :=
      ∀ (x y : N _⦋0⦌) (t : SSet.Edge x y), ∃ f : cx e t.edge 0 ⟶ cx e t.edge 1,
        IsMapOf e t.edge f ∧ ComposableArrows.mk₁ (H.map (SSet.HomotopyCategory.homMk t)) =
          ComposableArrows.mk₁ (HomologicalComplex.homologyMap f n)
    let vertex {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) :
        C _⦋0⦌ := σ.app (.op ⦋0⦌) (squareShapeVertex i j)
    let FiberSequence {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
    let Exact {C D : SSet.{max u v}} (F : C ⟶ D) : Prop :=
      (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (.op ⦋0⦌) x)) ∧
      ∀ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
    let TExact {C D : SSet.{max u v}} (P : ObjectProperty C.HomotopyCategory)
        (P' : ObjectProperty D.HomotopyCategory) (F : C ⟶ D) : Prop :=
      Exact F ∧ ∀ X, P X → P' ((SSet.mapHomotopyCategory F).obj X)
    let diagram {K C : SSet.{max u v}} (X : ((ihom K).obj C).HomotopyCategory) : K ⟶ C :=
      (SSet.functionSpaceVertexEquiv K C).symm (SSet.HomotopyCategory.objEquiv X)
    let heart {C : SSet.{max u v}} (P Q : ObjectProperty C.HomotopyCategory) : C.Subcomplex :=
      fullSubcategory C (P ⊓ Q)
    let ho {C D : SSet.{max u v}} (F : C ⟶ D) : C.HomotopyCategory ⥤ D.HomotopyCategory :=
      SSet.mapHomotopyCategory F
    ∀ (M : SSet.{max u v}) (e : NerveData (ChMinus A) M) (N : SSet.{max u v})
      (e' : NerveData (ChMinus B) N),
      ((∀ n, ∃! H, IsHomology e n H) ∧ ∀ n, ∃! H, IsHomology e' n H) ∧
      ∀ (H : M.HomotopyCategory ⥤ A) (H' : ℤ → N.HomotopyCategory ⥤ B), IsHomology e 0 H →
        (∀ n, IsHomology e' n (H' n)) → ∀ f : A ⥤ B, PreservesFiniteColimits f →
        let D : M.Subcomplex := heart (geZero e) (leZero e)
        let E : ((ihom M).obj N).Subcomplex := fullSubcategory ((ihom M).obj N) fun X =>
          TExact (geZero e) (geZero e') (diagram X) ∧
            ∀ Y, (geZero e ⊓ leZero e) Y → Projective (H.obj Y) →
              (geZero e' ⊓ leZero e') ((ho (diagram X)).obj Y)
        let R (n : ℤ) : (E : SSet.{max u v}).HomotopyCategory ⥤
            (D : SSet.{max u v}).HomotopyCategory ⥤ B :=
          ho E.ι ⋙ SSet.homotopyCategoryFunctionSpaceComparison M N ⋙
            (Functor.whiskeringLeft _ _ _).obj (ho D.ι) ⋙ (Functor.whiskeringRight _ _ _).obj (H' n)
        let Extends (F : (E : SSet.{max u v}).HomotopyCategory) : Type (max u v) :=
          (R 0).obj F ≅ ho D.ι ⋙ H ⋙ f
        (∃ F, Nonempty (Extends F)) ∧
        (∀ F F' (α : Extends F) (α' : Extends F'),
          ∃! β : F ≅ F', (R 0).map β.hom ≫ α'.hom = α.hom) ∧
        ∀ F, Nonempty (Extends F) → ∀ [f.Additive] (n : ℕ),
          Nonempty ((R n).obj F ≅ ho D.ι ⋙ H ⋙ f.leftDerived n)

end HASpec
