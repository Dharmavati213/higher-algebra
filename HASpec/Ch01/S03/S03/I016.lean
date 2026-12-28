module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset MonoidalCategory MonoidalClosed HigherToposTheory
open CartesianMonoidalCategory (snd lift)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.3.16 (p. 106). Let `A` be an abelian category with enough
projective objects. The t-structure on `D⁻(A)` is right bounded and left complete.

The derived ∞-category is Definition 1.3.2.7, with the same text for `Map`, `d`, `comp`, `IsSub`,
`Fam`, `Eqn`, `op`, `NerveData` and `ChMinus`. So `N` with `NerveData ChMinus N` is the differential
graded nerve of the right bounded complexes in `Aproj`, the full subcategory of projective objects.
By Definition 1.3.2.7 it exists and is unique. `cx x` is the complex in `A` at a vertex `x`.
`geZero` and `leZero` are the two halves of the t-structure of Proposition 1.3.2.19, the complexes
with no homology in negative degrees and those with no homology in positive degrees. That
proposition says that this is a t-structure on a stable ∞-category.

The two notions are those of the source.
* Right bounded is defined in the text before 1.2.1.17. Every object lies in some `D⁻(A)≥-n`. Here
  `shift P n` is the class of the objects `X[n]` with `X` in `P`. The object `X[n]` is the term
  `s n` of a family of successive suspensions with `s 0 = X`.
* Left complete is defined in the text before 1.2.1.18. A canonical functor `θ` from `D⁻(A)` to its
  left completion is an equivalence. This is the condition with the homotopy limit of the tower of
  the `D⁻(A)≤n`. It is not the condition of Proposition 1.2.1.19 that only zero objects lie in all
  `D⁻(A)≥n`. That criterion needs countable products, which `D⁻(A)` may not have.

The left completion `completion Q` and `Canonical` are those of 1.2.1.17. The objects of
`completion Q` are the functors `F` from the ordered set of integers with `F n` in `D⁻(A)≤-n`, such
that `F m ⟶ F n` exhibits `F n` as the truncation of `F m` for `m ≤ n`. `Canonical Q θ` says that
there is a transformation with components `x ⟶ θ x n` that exhibit `θ x n` as the truncation of `x`.
By 1.2.1.17 such a `θ` exists and any two are equivalent, so its choice does not matter. -/
def derivedLeftComplete : Prop :=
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
      ∀ᶠ n : ℤ in Filter.atBot, Limits.IsZero (M.X n)
    let incl := (isProjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)
    let vertex {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) :
        C _⦋0⦌ := σ.app (.op ⦋0⦌) (squareShapeVertex i j)
    let FiberSequence {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
    let CofiberSequence {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
    let Stable (C : SSet.{max u v}) : Prop :=
      IsPointed C ∧
      (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
        ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
      ∀ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
        (FiberSequence σ ↔ CofiberSequence σ)
    let Suspension {C : SSet.{max u v}} (x y : C _⦋0⦌) : Prop :=
      ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
        vertex σ 0 0 = x ∧ vertex σ 1 1 = y
    let shift {C : SSet.{max u v}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
        ObjectProperty C.HomotopyCategory := fun X =>
      ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
        P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
    let IsTStructure {C : SSet.{max u v}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
      P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
      (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
      (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
      ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧
        vertex σ 1 0 = x ∧ P (SSet.HomotopyCategory.mk (vertex σ 0 0)) ∧
        shift Q (-1) (SSet.HomotopyCategory.mk (vertex σ 1 1))
    let Z : SSet.{max u v} := nerve (ULift.{max u v} ℤ)
    let point (n : ℤ) : Z _⦋0⦌ := ComposableArrows.mk₀ (ULift.up n)
    let arrow (m n : ℤ) (h : m ≤ n) : (Δ[1] : SSet.{max u v}) ⟶ Z :=
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 h)))
    let diagram {K C : SSet.{max u v}} (X : ((ihom K).obj C).HomotopyCategory) : K ⟶ C :=
      (SSet.functionSpaceVertexEquiv K C).symm (SSet.HomotopyCategory.objEquiv X)
    let IsTower {C : SSet.{max u v}} (Q : ObjectProperty C.HomotopyCategory) (F : Z ⟶ C) : Prop :=
      (∀ n, shift Q (-n) (SSet.HomotopyCategory.mk (F.app (.op ⦋0⦌) (point n)))) ∧
      ∀ (m n : ℤ) (h : m ≤ n), IsLocalizationMorphism (shift Q (-n)) (arrow m n h ≫ F)
    let completion {C : SSet.{max u v}} (Q : ObjectProperty C.HomotopyCategory) :
        ((ihom Z).obj C).Subcomplex :=
      fullSubcategory ((ihom Z).obj C) fun X => IsTower Q (diagram X)
    let Canonical {C : SSet.{max u v}} (Q : ObjectProperty C.HomotopyCategory)
        (θ : C ⟶ completion Q) : Prop :=
      ∃ η : SSet.Homotopy (snd Z C) (uncurry (θ ≫ (completion Q).ι)), ∀ (n : ℤ) (x : C _⦋0⦌),
        IsLocalizationMorphism (shift Q (-n)) (lift (SSet.const (point n, x)) (𝟙 Δ[1]) ≫ η.h)
    let LeftComplete {C : SSet.{max u v}} (Q : ObjectProperty C.HomotopyCategory) : Prop :=
      ∃ θ : C ⟶ completion Q, Canonical Q θ ∧ SSet.categoricalEquivalences θ
    ∀ (N : SSet.{max u v}) (e : NerveData ChMinus N),
      let cx (x : N _⦋0⦌) : ChainComplex A ℤ := incl.obj ((e.1 0 x).1.1 0).obj
      let geZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ n < 0, Limits.IsZero ((cx x).homology n)
      let leZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ n > 0, Limits.IsZero ((cx x).homology n)
      (∀ X, ∃ n : ℤ, shift geZero (-n) X) ∧ LeftComplete leZero

end HASpec
