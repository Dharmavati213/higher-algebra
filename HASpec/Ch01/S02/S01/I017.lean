module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.2.1.17 (pp. 44–45), with the definition of the left completion
before it. Let `C` be a stable quasicategory with a t-structure.

The left completion is `completion Q`. It is the explicit model of the source, a full subcategory
of `Fun(Z, C)`, where `Z` is the nerve of the ordered set of integers. Its objects are the functors
`F` with `IsTower Q F`. (1) Each `F n` lies in `C≤-n`. (2) For `m ≤ n` the map `F m ⟶ F n` induces
an equivalence from `τ≤-n (F m)` to `F n`. The second condition says that the map exhibits `F n` as
a localization of `F m` with respect to `C≤-n`, in the sense of HTT, Definition 5.2.7.6.

The source first defines the left completion as the homotopy limit of the tower of the `C≤n` with
the functors `τ≤n`, and gets the explicit model from HTT, Section 3.3.3, where a limit is the
quasicategory of Cartesian sections of a Cartesian fibration. The tower here is covariant in `Z`, so
the dual form with coCartesian sections is used. The first clause is this comparison. The tower is
given by the projection `p` from `total` to `Z`, where `total` is the full subcategory of `Z × C` on
the pairs `(n, x)` with `x` in `C≤-n`. The clause says that `p` is a coCartesian fibration, that its
coCartesian edges over `m ≤ n` are the ones that exhibit a truncation `τ≤-n`, and that the objects
of `completion Q` are the coCartesian sections of `p`. It is enough to compare objects, because both
are full subcategories of the same functor quasicategory. A limit in the quasicategory of
quasicategories is not mentioned in the statement.

The other clauses are the printed ones.
1. The left completion is stable.
2. The functors with values in `C≥0` and those with values in `C≤0` are the two classes of a
   t-structure on it. `through Q R` is the class of the functors in `completion Q` that factor
   through the full subcategory on `R`, so all values count.
3. There is a canonical functor `θ` from `C` to the left completion. `Canonical Q θ` describes it.
   There is a transformation with components `x ⟶ θ x n`, natural in `x` and `n`, and each
   component exhibits `θ x n` as the truncation `τ≤-n x`. Such a `θ` exists, and any two are
   equivalent. Every such `θ` is exact and restricts to an equivalence from `C≤0` to the class `≤0`
   of the completion. `Exact` is the condition in the text before 1.1.4.1.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`,
written directly on `C`, and `shift P n`, `shift Q n` are `C≥n`, `C≤n`. These are the conditions of
1.2.1.4, where they are compared with t-structures on the triangulated category `hC`. `Stable`
lists the conditions of 1.1.1.9. -/
@[expose] public def HASpec.leftCompletion : Prop :=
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
  let through {C : SSet.{u}} (Q R : ObjectProperty C.HomotopyCategory) :
      ObjectProperty (completion Q : SSet.{u}).HomotopyCategory := fun X ↦
    SSet.Subcomplex.range (diagram ((SSet.mapHomotopyCategory (completion Q).ι).obj X)) ≤
      fullSubcategory C R
  let Canonical {C : SSet.{u}} (Q : ObjectProperty C.HomotopyCategory)
      (θ : C ⟶ completion Q) : Prop :=
    ∃ η : SSet.Homotopy (snd Z C) (uncurry (θ ≫ (completion Q).ι)), ∀ (n : ℤ) (x : C _⦋0⦌),
      IsLocalizationMorphism (shift Q (-n)) (lift (SSet.const (point n, x)) (𝟙 Δ[1]) ≫ η.h)
  ∀ (C : SSet.{u}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q →
    let total : (Z ⊗ C).Subcomplex := fullSubcategory (Z ⊗ C) fun X ↦
      ∃ (n : ℤ) (x : C _⦋0⦌), shift Q (-n) (SSet.HomotopyCategory.mk x) ∧
        X = SSet.HomotopyCategory.mk (point n, x)
    let p : (total : SSet.{u}) ⟶ Z := total.ι ≫ fst Z C
    let completed : SSet.{u} := completion Q
    (IsCocartesianFibration p ∧
      (∀ (e : (Δ[1] : SSet.{u}) ⟶ total) (m n : ℤ) (h : m ≤ n), e ≫ p = arrow m n h →
        (IsCocartesianEdge p e ↔
          IsLocalizationMorphism (shift Q (-n)) (e ≫ total.ι ≫ snd Z C))) ∧
      ∀ F : Z ⟶ C, IsTower Q F ↔ ∃ s : Z ⟶ total, s ≫ total.ι = lift (𝟙 Z) F ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ Z, IsCocartesianEdge p (e ≫ s)) ∧
    Stable completed ∧
    IsTStructure (through Q P) (through Q Q) ∧
    (∃ θ : C ⟶ completed, Canonical Q θ) ∧
    (∀ θ θ' : C ⟶ completed, Canonical Q θ → Canonical Q θ' → AreHomotopic θ θ') ∧
    ∀ θ : C ⟶ completed, Canonical Q θ → Exact θ ∧
      ∃ θ₀ : (fullSubcategory C Q : SSet.{u}) ⟶ fullSubcategory completed (through Q Q),
        θ₀ ≫ (fullSubcategory completed (through Q Q)).ι = (fullSubcategory C Q).ι ≫ θ ∧
          SSet.categoricalEquivalences θ₀
