module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.3.3.11 (p. 103). Let `C` and `C'` be stable quasicategories with
t-structures.

1. Suppose that `C` is right bounded, so that every object lies in some `C≥n`. Then restriction to
   `C≥0` gives an equivalence from the right t-exact functors `C ⟶ C'` to the right exact functors
   `C≥0 ⟶ C'≥0`. The first ones are the full subcategory `RightTExactFun` of `Fun(C, C')`. The
   second ones are the full subcategory `RightExactFun` of `Fun(C≥0, C'≥0)`. The printed `θ` takes
   values in `Fun(C≥0, C')`. So the claim is that there is a functor `θ₀` between the two full
   subcategories whose composite with the inclusion in `Fun(C≥0, C')` is `θ`, and that `θ₀` is an
   equivalence. There is only one such `θ₀`, because the inclusion is a monomorphism.
2. Suppose that `C` and `C'` are left complete. Then `C≥0` and `C'≥0` have geometric realizations.
   A functor `C≥0 ⟶ C'≥0` is right exact if and only if it preserves finite coproducts and
   geometric realizations. All colimits are formed in `C≥0` and `C'≥0`.

A functor `F` is right t-exact if it is exact and maps `C≥0` into `C'≥0`. This is Definition
1.3.3.1. `Exact` is the condition in the text before 1.1.4.1. Right exact is the notion of Higher
Topos Theory, Definition 5.3.2.1. Since `C≥0` has finite colimits, it means that finite colimits
are preserved. `Δop`, `Admits` and `Preserves` are as in 1.3.3.10. The finite coproducts are the
colimits over the nerves of finite discrete categories, and the empty one is included.

`C` is left complete if a canonical functor `θ` to its left completion is an equivalence, as in the
text before 1.2.1.18. The left completion `completion Q` and `Canonical` are those of 1.2.1.17. Any
two canonical functors are equivalent, so the choice of `θ` does not matter.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`,
written directly on `C`, and `shift P n`, `shift Q n` are `C≥n`, `C≤n`. These are the conditions of
1.2.1.4, where they are compared with t-structures on the triangulated category `hC`. `Stable`
lists the conditions of 1.1.1.9. -/
@[expose] public def HASpec.rightTExactConnectiveRestriction : Prop :=
  let vertex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{u}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {C : SSet.{u}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X ↦
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
      P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
  let IsTStructure {C : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (SSet.HomotopyCategory.mk (vertex σ 0 0)) ∧
      shift Q (-1) (SSet.HomotopyCategory.mk (vertex σ 1 1))
  let Exact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
  let Z : SSet.{u} := nerve (ULift.{u} ℤ)
  let point (n : ℤ) : Z _⦋0⦌ := ComposableArrows.mk₀ (ULift.up n)
  let arrow (m n : ℤ) (h : m ≤ n) : (Δ[1] : SSet.{u}) ⟶ Z :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 h)))
  let diagram {K C : SSet.{u}} (X : ((ihom K).obj C).HomotopyCategory) : K ⟶ C :=
    (SSet.functionSpaceVertexEquiv K C).symm (SSet.HomotopyCategory.objEquiv X)
  let IsTower {C : SSet.{u}} (Q : ObjectProperty C.HomotopyCategory) (F : Z ⟶ C) : Prop :=
    (∀ n, shift Q (-n) (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (point n)))) ∧
    ∀ (m n : ℤ) (h : m ≤ n), IsLocalizationMorphism (shift Q (-n)) (arrow m n h ≫ F)
  let completion {C : SSet.{u}} (Q : ObjectProperty C.HomotopyCategory) :
      ((ihom Z).obj C).Subcomplex :=
    fullSubcategory ((ihom Z).obj C) fun X ↦ IsTower Q (diagram X)
  let Canonical {C : SSet.{u}} (Q : ObjectProperty C.HomotopyCategory)
      (θ : C ⟶ completion Q) : Prop :=
    ∃ η : SSet.Homotopy (snd Z C) (uncurry (θ ≫ (completion Q).ι)), ∀ (n : ℤ) (x : C _⦋0⦌),
      IsLocalizationMorphism (shift Q (-n)) (lift (SSet.const (point n, x)) (𝟙 Δ[1]) ≫ η.h)
  let LeftComplete {C : SSet.{u}} (Q : ObjectProperty C.HomotopyCategory) : Prop :=
    ∃ θ : C ⟶ completion Q, Canonical Q θ ∧ SSet.categoricalEquivalences θ
  let Δop : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)
  let Admits (K C : SSet.{u}) : Prop := ∀ p : K ⟶ C,
    ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, simplicialJoinInl K Δ[0] ≫ c = p ∧
      IsColimitDiagram c
  let Preserves (K : SSet.{u}) {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ F)
  ∀ (C C' : SSet.{u}) [C.Quasicategory] [C'.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory)
    (P' Q' : ObjectProperty C'.HomotopyCategory), Stable C → Stable C' → IsTStructure P Q →
    IsTStructure P' Q' →
    let geZero : C.Subcomplex := fullSubcategory C P
    let geZero' : C'.Subcomplex := fullSubcategory C' P'
    let RightTExact (F : C ⟶ C') : Prop :=
      Exact F ∧ SSet.Subcomplex.range (geZero.ι ≫ F) ≤ geZero'
    let RightTExactFun : ((ihom C).obj C').Subcomplex :=
      fullSubcategory _ fun X ↦ RightTExact (diagram X)
    let RightExactFun : ((ihom (geZero : SSet.{u})).obj geZero').Subcomplex :=
      fullSubcategory _ fun X ↦ IsRightExact (diagram X)
    let θ : (ihom C).obj C' ⟶ (ihom (geZero : SSet.{u})).obj C' := (pre geZero.ι).app C'
    ((∀ x : C _⦋0⦌, ∃ n : ℤ, shift P n (SSet.HomotopyCategory.mk x)) →
      ∃ θ₀ : (RightTExactFun : SSet.{u}) ⟶ RightExactFun,
        θ₀ ≫ RightExactFun.ι ≫ (ihom _).map geZero'.ι = RightTExactFun.ι ≫ θ ∧
          SSet.categoricalEquivalences θ₀) ∧
    (LeftComplete Q → LeftComplete Q' →
      Admits Δop geZero ∧ Admits Δop geZero' ∧
      ∀ F : (geZero : SSet.{u}) ⟶ geZero', IsRightExact F ↔
        (∀ (J : Type u) [Finite J], Preserves (nerve (Discrete J)) F) ∧ Preserves Δop F)
