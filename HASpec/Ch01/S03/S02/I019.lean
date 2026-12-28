module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.HomotopicMorphisms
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

open CategoryTheory CategoryTheory.Limits Finset MonoidalCategory HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.2.19. Let `A` be an abelian category with enough projective
objects. The complexes whose homology vanishes in negative degrees, and those whose homology
vanishes in positive degrees, are the two halves of a t-structure on the derived ∞-category `D⁻(A)`.
Its heart is equivalent to the nerve of `A`, by the functor that takes the homology in degree zero.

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
* `NerveData Q N` consists of bijections from the simplices of `N` to the families with `Eqn`, such
  that the operators of `N` are given by `op`. So it says that `N` is the differential graded nerve
  of the complexes in `Q`. By Definition 1.3.2.7 there is such an `N` for `ChMinus`, and it is
  unique up to isomorphism.

Let `N` be the derived ∞-category. `cx s i` is the complex at the vertex `i` of a simplex `s`, as a
complex in `A`. The classes `geZero` and `leZero` are the printed `D⁻≥0(A)` and `D⁻≤0(A)`. They
consist of the complexes with zero homology in degrees `n < 0`, and in degrees `n > 0`.

`Stable` lists the conditions of Definition 1.1.1.9. `IsTStructure P Q` says that `P` and `Q` are
the classes `C≥0` and `C≤0` of a t-structure on `C`. This is Definition 1.2.1.4, with the conditions
of Definition 1.2.1.1 written directly on `C`. `Suspension x y` says that `y` is a model of `x[1]`,
and `shift P n` is the class of the objects `x[n]` for `x` in `P`. The two classes are closed under
isomorphism in the homotopy category. (1) There is only one map in the homotopy category from an
object of `C≥0` to an object of `C≤0[-1]`. (2) `C≥0[1]` lies in `C≥0`, and `C≤0[-1]` lies in `C≤0`.
(3) Every object is the middle term of a fiber sequence with first term in `C≥0` and last term in
`C≤0[-1]`.

The heart is Definition 1.2.1.11. It is the full subcategory on the objects in both classes. An edge
`t` of `N` is a chain map, and `IsMapOf t f` says that this chain map is `f`. The claims about the
heart are as follows.
* There is exactly one functor `Φ` from the heart to the nerve of `A` with `HZero Φ`. This condition
  says that `Φ` sends an edge with chain map `f` to the map `H₀(f)`. So it sends a complex to its
  homology `H₀`, as one sees on the degenerate edges.
* This functor is an equivalence of ∞-categories. It is the canonical equivalence of the source. The
  source does not name it in the proposition, but the proof uses the functor `H₀`.
* It has an inverse `Ψ`, up to homotopy, such that every complex `Ψ X` vanishes in negative
  degrees. The complex `Ψ X` lies in the heart, so it is a projective resolution of `H₀(Ψ X)`, and
  this object is isomorphic to `X`, naturally in `X`. This clause is an addition. It follows from
  the proof in the source. -/
def derivedTStructure : Prop :=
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
    ∀ (N : SSet.{max u v}) (e : NerveData ChMinus N),
      let cx {n : ℕ} (s : N _⦋n⦌) (i : Fin (n + 1)) : ChainComplex A ℤ :=
        incl.obj ((e.1 n s).1.1 i).obj
      let geZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ n < 0, Limits.IsZero ((cx x 0).homology n)
      let leZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ n > 0, Limits.IsZero ((cx x 0).homology n)
      let heart : N.Subcomplex := fullSubcategory N (geZero ⊓ leZero)
      let IsMapOf (t : N _⦋1⦌) (f : cx t 0 ⟶ cx t 1) : Prop :=
        ∀ k : ℤ, f.f k ≫ ((cx t 1).XIsoOfEq (add_zero k).symm).hom =
          ((e.1 1 t).1.2 univ (by simp [IsSub, Fin.forall_fin_two] : IsSub univ 0 1 0) k).hom
      let HZero (Φ : (heart : SSet.{max u v}) ⟶ nerve A) : Prop :=
        ∀ t : (heart : SSet.{max u v}) _⦋1⦌, ∃ f : cx t.1 0 ⟶ cx t.1 1, IsMapOf t.1 f ∧
          Φ.app (.op ⦋1⦌) t = ComposableArrows.mk₁ (HomologicalComplex.homologyMap f 0)
      N.Quasicategory ∧ Stable N ∧ IsTStructure geZero leZero ∧
      (∃! Φ, HZero Φ) ∧
      ∀ Φ, HZero Φ → SSet.categoricalEquivalences Φ ∧
        ∃ Ψ : nerve A ⟶ (heart : SSet.{max u v}),
          (∀ X : (nerve A) _⦋0⦌, ∀ n < 0,
            Limits.IsZero ((cx (Ψ.app (.op ⦋0⦌) X).1 0).X n)) ∧
          AreHomotopic (Ψ ≫ Φ) (𝟙 _) ∧ AreHomotopic (Φ ≫ Ψ) (𝟙 _)

end HASpec
