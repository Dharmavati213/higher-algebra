module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.NerveReconstruction
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.ExactFunctor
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

/-- Higher Algebra, Theorem 1.3.3.2 (p. 97). Let `A` be an abelian category with enough projective
objects and let `C` be a stable ∞-category with a left complete t-structure. Let `E` be the full
subcategory of `Fun(D⁻(A), C)` on the right t-exact functors that carry projective objects of `A`
into the heart of `C`. Sending `F` to `τ≤0 ∘ (F | D⁻(A)♥)` gives an equivalence from `E` to the
nerve of the category of right exact functors from `A` to the heart of `C`.

The derived ∞-category is Definition 1.3.2.7, with the same text for `Map`, `d`, `comp`, `IsSub`,
`Fam`, `Eqn`, `op`, `NerveData` and `ChMinus`. So `N` with `NerveData ChMinus N` is the differential
graded nerve of the right bounded complexes in `Aproj`. By Definition 1.3.2.7 there is such an `N`,
and it is unique up to isomorphism. `geZero` and `leZero` are the two halves of its t-structure from
Proposition 1.3.2.19, the complexes with no homology in negative degrees and those with no homology
in positive degrees.

The functor `H` with `IsH0 H` is the zeroth homology, as a functor from the homotopy category of `N`
to `A`. It sends the class of an edge with chain map `f` to `H₀(f)`. The equality of `mk₁` also
fixes the values on objects. On the heart it is the equivalence of Proposition 1.3.2.19. The first
clause says that there is exactly one such functor. This is the only place where the heart of
`D⁻(A)` is identified with `A`. An object of the heart stands for the object `H₀` of `A`. So a
projective object of `A` is an object `Y` of the heart such that `H₀(Y)` is projective.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`.
This is Definition 1.2.1.4, written directly on `C`. `Stable` lists the conditions of Definition
1.1.1.9. `heart P Q` is the full subcategory on the objects in both classes. `LeftComplete Q` is the
definition in the text before Remark 1.2.1.18. A canonical functor from `C` to its left completion
is an equivalence. The left completion `completion Q` and `Canonical` are those of Proposition
1.2.1.17. The functor `τ` is any left adjoint of the inclusion of `C≤0`, as in Notation 1.2.1.7. By
that item it exists and any two are homotopic.

The category of right exact functors is Mathlib's `A ⥤ᵣ B`, the functors that preserve finite
colimits. Here `B` is the homotopy category of the heart of `C`. By Remark 1.2.1.12 the heart is the
nerve of `B`.

A functor from an ∞-category to the nerve of a category is the same as a functor from its homotopy
category to that category. So the printed construction is described on homotopy categories.
* `R` is the printed construction. It sends `F` to the functor `Y ↦ τ≤0 F(Y)` on the heart of
  `D⁻(A)`, with values in the homotopy category of `C`. A transformation goes to its components. The
  library functor `homotopyCategoryFunctionSpaceComparison` sends a functor of ∞-categories to the
  functor on homotopy categories.
* `Determines T` says that `T` is the construction with values in right exact functors. There is an
  isomorphism `τ≤0 F(Y) ≅ T(F)(H₀(Y))`, natural in `F` and in `Y`. On the right the inclusion of the
  heart of `C` is applied. So the values `τ≤0 F(Y)` lie in the heart.
* Such a `T` exists and is unique up to isomorphism. This contains the claim that the functor from
  `A` to the heart is right exact.
* For every such `T` the functor from `E` to the nerve of the category of right exact functors is an
  equivalence of ∞-categories. It is the canonical map from `E` to the nerve of its homotopy
  category, followed by the nerve of `T`.

`C` has the universe level of `D⁻(A)`. The universe levels of `A` are independent. -/
def derivedUniversalProperty : Prop :=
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
    let Exact {C D : SSet.{max u v}} (F : C ⟶ D) : Prop :=
      (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (.op ⦋0⦌) x)) ∧
      ∀ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
    let TExact {C D : SSet.{max u v}} (P : ObjectProperty C.HomotopyCategory)
        (P' : ObjectProperty D.HomotopyCategory) (F : C ⟶ D) : Prop :=
      Exact F ∧ ∀ X, P X → P' ((SSet.mapHomotopyCategory F).obj X)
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
    let heart {C : SSet.{max u v}} (P Q : ObjectProperty C.HomotopyCategory) : C.Subcomplex :=
      fullSubcategory C (P ⊓ Q)
    let ho {C D : SSet.{max u v}} (F : C ⟶ D) : C.HomotopyCategory ⥤ D.HomotopyCategory :=
      SSet.mapHomotopyCategory F
    ∀ (N : SSet.{max u v}) (e : NerveData ChMinus N),
      let cx {n : ℕ} (s : N _⦋n⦌) (i : Fin (n + 1)) : ChainComplex A ℤ :=
        incl.obj ((e.1 n s).1.1 i).obj
      let geZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ n < 0, Limits.IsZero ((cx x 0).homology n)
      let leZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ n > 0, Limits.IsZero ((cx x 0).homology n)
      let IsMapOf (t : N _⦋1⦌) (f : cx t 0 ⟶ cx t 1) : Prop :=
        ∀ k : ℤ, f.f k ≫ ((cx t 1).XIsoOfEq (add_zero k).symm).hom =
          ((e.1 1 t).1.2 univ (by simp [IsSub, Fin.forall_fin_two] : IsSub univ 0 1 0) k).hom
      let IsH0 (H : N.HomotopyCategory ⥤ A) : Prop :=
        ∀ (x y : N _⦋0⦌) (t : SSet.Edge x y), ∃ f : cx t.edge 0 ⟶ cx t.edge 1, IsMapOf t.edge f ∧
          ComposableArrows.mk₁ (H.map (SSet.HomotopyCategory.homMk t)) =
            ComposableArrows.mk₁ (HomologicalComplex.homologyMap f 0)
      (∃! H, IsH0 H) ∧ ∀ H, IsH0 H →
      ∀ (C : SSet.{max u v}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
        IsTStructure P Q → LeftComplete Q → ∀ τ : C ⟶ fullSubcategory C Q,
        IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι →
        let E : ((ihom N).obj C).Subcomplex := fullSubcategory ((ihom N).obj C) fun X =>
          TExact geZero P (diagram X) ∧ ∀ Y, (geZero ⊓ leZero) Y → Projective (H.obj Y) →
            (P ⊓ Q) ((ho (diagram X)).obj Y)
        let R : (E : SSet.{max u v}).HomotopyCategory ⥤
            (heart geZero leZero : SSet.{max u v}).HomotopyCategory ⥤ C.HomotopyCategory :=
          ho E.ι ⋙ SSet.homotopyCategoryFunctionSpaceComparison N C ⋙
            (Functor.whiskeringLeft _ _ _).obj (ho (heart geZero leZero).ι) ⋙
            (Functor.whiskeringRight _ _ _).obj (ho (τ ≫ (fullSubcategory C Q).ι))
        let Determines (T : (E : SSet.{max u v}).HomotopyCategory ⥤
            (A ⥤ᵣ (heart P Q : SSet.{max u v}).HomotopyCategory)) : Prop :=
          Nonempty (R ≅ T ⋙ RightExactFunctor.forget _ _ ⋙
            (Functor.whiskeringLeft _ _ _).obj (ho (heart geZero leZero).ι ⋙ H) ⋙
            (Functor.whiskeringRight _ _ _).obj (ho (heart P Q).ι))
        (∃ T, Determines T) ∧ (∀ T T', Determines T → Determines T' → Nonempty (T ≅ T')) ∧
          ∀ T, Determines T → SSet.categoricalEquivalences
            (homotopyCategoryNerveComparison (E : SSet.{max u v}) ≫ nerveMap T)

end HASpec
