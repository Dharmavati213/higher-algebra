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

/-- Higher Algebra, Proposition 1.2.1.19 (pp. 45–46). Let `C` be a stable quasicategory with a
t-structure. Suppose that `C` has countable products and that `C≥0` is stable under them. Then `C`
is left complete if and only if every object that lies in `C≥n` for all integers `n` is a zero
object.

A product is a limit of a diagram on a discrete simplicial set, the constant simplicial set on a
type `J`. Countable types include the finite ones, whose products exist in every stable
quasicategory. The second hypothesis says that a limit cone with all factors in `C≥0` has its limit
in `C≥0`.

`C` is left complete if a canonical functor `θ` to its left completion is an equivalence, as in the
text before 1.2.1.18. The left completion `completion Q` and `Canonical` are those of 1.2.1.17. Any
two canonical functors are equivalent, so the choice of `θ` does not matter.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`,
written directly on `C`, and `shift P n`, `shift Q n` are `C≥n`, `C≤n`. These are the conditions of
1.2.1.4, where they are compared with t-structures on the triangulated category `hC`. `Stable`
lists the conditions of 1.1.1.9. -/
@[expose] public def HASpec.leftCompleteCriterion : Prop :=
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
  ∀ (C : SSet.{u}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q →
    (∀ (J : Type u) [Countable J] (q : (SimplicialObject.const (Type u)).obj J ⟶ C),
      ∃ p : simplicialJoin (Δ[0] : SSet.{u}) ((SimplicialObject.const (Type u)).obj J) ⟶ C,
        IsLimitDiagram p ∧ simplicialJoinInr _ _ ≫ p = q) →
    (∀ (J : Type u) [Countable J]
      (p : simplicialJoin (Δ[0] : SSet.{u}) ((SimplicialObject.const (Type u)).obj J) ⟶ C),
      IsLimitDiagram p → SSet.Subcomplex.range (simplicialJoinInr _ _ ≫ p) ≤ fullSubcategory C P →
        SSet.Subcomplex.range p ≤ fullSubcategory C P) →
    (LeftComplete Q ↔ ∀ x : C _⦋0⦌,
      (∀ n : ℤ, shift P n (SSet.HomotopyCategory.mk x)) → IsZero C x)
