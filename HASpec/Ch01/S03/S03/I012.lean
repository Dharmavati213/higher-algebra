module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset MonoidalCategory MonoidalClosed Opposite
  HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.3.12 (p. 105). Let `A` be an abelian category with enough
projective objects, and let `C` be a stable quasicategory with a left complete t-structure.
Restriction to the projective objects of `A` gives an equivalence from the right t-exact functors
`D⁻(A) ⟶ C` to the functors from the nerve of `Aproj` to `C≥0` that preserve finite coproducts.
Here `Aproj` is the full subcategory of projective objects.

**The derived ∞-category.** It is Definition 1.3.2.7, with the same text for `Map`, `d`, `comp`,
`IsSub`, `Fam`, `Eqn`, `op`, `NerveData` and `ChMinus` as in Proposition 1.3.2.19. So `N` with
`NerveData ChMinus N` is the differential graded nerve of the right bounded complexes in `Aproj`. By
Definition 1.3.2.7 there is such an `N`, and it is unique up to isomorphism. `cx x` is the complex
in `A` at a vertex `x`, and `geZero` is the class `D⁻≥0(A)` of the t-structure of Proposition
1.3.2.19. It consists of the complexes with zero homology in negative degrees.

**The restriction.** The source views the nerve of `Aproj` as a subcategory of `D⁻(A)` and does not
give the inclusion. It is the functor `j` with `DegreeZero j`. An object `P` goes to the complex
with `P` in degree zero and zero objects elsewhere. For a chain of maps, the element `f_I` for
`I = {a < b}` is the composite map from the object `a` to the object `b`, in degree zero, and the
elements `f_I` for larger `I` are zero. The first clause says that there is exactly one such `j`.
The printed restriction functor is `(pre j).app C`, from `Fun(N, C)` to `Fun(N(Aproj), C)`.

**The equivalence.** A functor is right t-exact if it is exact and maps `D⁻≥0(A)` into `C≥0`. This
is Definition 1.3.3.1, and `Exact` is the condition in the text before 1.1.4.1. `RightTExactFun` is
the full subcategory of these functors in `Fun(N, C)`. `CoproductFun` is the full subcategory of
`Fun(N(Aproj), C≥0)` on the functors which preserve colimits over the nerves of finite discrete
categories. The empty one is included, so the zero object goes to a zero object. The claim is that
there is a functor `θ` between the two full subcategories whose composite with the inclusion in
`Fun(N(Aproj), C)` is the restriction, and that `θ` is an equivalence. There is only one such `θ`,
because the inclusion is a monomorphism.

`C` is left complete if a canonical functor to its left completion is an equivalence, as in the text
before 1.2.1.18. The left completion `completion Q` and `Canonical` are those of 1.2.1.17.
`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`,
written directly on `C`, as in 1.2.1.4, and `shift P n`, `shift Q n` are `C≥n`, `C≤n`. `geZero'` is
the printed `C≥0` as a full subcategory. `Stable` lists the conditions of 1.1.1.9. -/
def rightTExactProjectiveRestriction : Prop :=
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
        ObjectProperty C.HomotopyCategory := fun X ↦
      ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
        P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
    let IsTStructure {C : SSet.{max u v}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
      P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
      (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
      (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
      ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧
        vertex σ 1 0 = x ∧ P (SSet.HomotopyCategory.mk (vertex σ 0 0)) ∧
        shift Q (-1) (SSet.HomotopyCategory.mk (vertex σ 1 1))
    let Exact {C D : SSet.{max u v}} (F : C ⟶ D) : Prop :=
      (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (.op ⦋0⦌) x)) ∧
      ∀ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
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
      fullSubcategory ((ihom Z).obj C) fun X ↦ IsTower Q (diagram X)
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
      let inZero {n : ℕ} (s : (nerve (isProjective A).FullSubcategory) _⦋n⦌) : Fam ChMinus n :=
        ⟨fun i => ⟨(HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj (s.obj i),
            Filter.eventually_atBot.2 ⟨-1, fun _ h =>
              HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)⟩⟩,
          fun I {a b m} h k => if hm : m = 0 then
            ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).map
              (s.map (homOfLE h.2.2.1.le))).f k ≫ (HomologicalComplex.XIsoOfEq _ (by lia)).hom
            else 0⟩
      let DegreeZero (j : nerve (isProjective A).FullSubcategory ⟶ N) : Prop :=
        ∀ (n : ℕ) (s : (nerve (isProjective A).FullSubcategory) _⦋n⦌),
          (e.1 n (j.app (.op ⦋n⦌) s)).1 = inZero s
      (∃! j, DegreeZero j) ∧
      ∀ (C : SSet.{max u v}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory),
        Stable C → IsTStructure P Q → LeftComplete Q →
        let geZero' : C.Subcomplex := fullSubcategory C P
        let RightTExact (F : N ⟶ C) : Prop :=
          Exact F ∧ SSet.Subcomplex.range ((fullSubcategory N geZero).ι ≫ F) ≤ geZero'
        let PreservesCoproducts (f : nerve (isProjective A).FullSubcategory ⟶ geZero') : Prop :=
          ∀ (J : Type (max u v)) [Finite J]
            (c : simplicialJoin (nerve (Discrete J)) (Δ[0] : SSet.{max u v}) ⟶
              nerve (isProjective A).FullSubcategory),
            IsColimitDiagram c → IsColimitDiagram (c ≫ f)
        let RightTExactFun : ((ihom N).obj C).Subcomplex :=
          fullSubcategory _ fun X => RightTExact (diagram X)
        let CoproductFun : ((ihom (nerve (isProjective A).FullSubcategory)).obj
            (geZero' : SSet.{max u v})).Subcomplex :=
          fullSubcategory _ fun X => PreservesCoproducts (diagram X)
        ∀ j, DegreeZero j →
          ∃ θ : (RightTExactFun : SSet.{max u v}) ⟶ CoproductFun,
            θ ≫ CoproductFun.ι ≫ (ihom _).map geZero'.ι = RightTExactFun.ι ≫ (pre j).app C ∧
              SSet.categoricalEquivalences θ

end HASpec
