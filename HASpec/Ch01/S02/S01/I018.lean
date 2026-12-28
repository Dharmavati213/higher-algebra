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

/-- Higher Algebra, Remark 1.2.1.18 (p. 45), with the definitions of `C⁺`, `C⁻`, `Cᵇ`, of left
bounded (p. 44) and of left complete (p. 45). `C` is a stable quasicategory with a t-structure.

`plus Q` is `C⁺`, the full subcategory on the union of all `C≤n`. In the same way `plus P` is `C⁻`,
and the intersection is `Cᵇ`. `C` is left bounded if every object lies in `C⁺`. It is left complete
if a canonical functor `θ` from `C` to its left completion is an equivalence. The source also calls
`C` right bounded if `C = C⁻`, and bounded if `C = Cᵇ`. These names are not used here. The left
completion, its t-structure and `Canonical` are those of 1.2.1.17. There any two canonical functors
are equivalent, so the choice of `θ` does not matter.

The first part is about one `C`.
1. `C⁺`, `C⁻` and `Cᵇ` are stable subcategories, as in 1.1.3.2.
2. `C⁺` is stable, the classes `C≥0` and `C≤0` restrict to a t-structure on it, and it is left
   bounded. The left completion is stable, with the t-structure of 1.2.1.17, and it is left
   complete.
3. Composition with the inclusion of `C⁺` is an equivalence `i` from the left completion of `C⁺` to
   that of `C`.
4. Every canonical `θ` restricts to an equivalence from `C⁺` to the subcategory `⁺` of the left
   completion of `C`.
The equivalences in 3 and 4 preserve and detect the two classes of the t-structures.

The second part makes the last sentence of the remark precise. The remark does not say which
functors are meant. Here they are the exact functors that map `≥0` to `≥0` and `≤0` to `≤0`, that
is, the functors that are both right and left t-exact in the sense of Definition 1.3.3.1 (p. 97).
These functors form a full subcategory `functors` of the functor quasicategory. The two
constructions act on it. `Restricts r` says that `r` restricts a functor to the subcategories `⁺`,
and `Completes c` says that `c` applies a functor to every value of a tower. There is exactly one
`r` and exactly one `c`. If the two quasicategories are left complete, then `r` is an equivalence.
If they are left bounded, then `c` is an equivalence. By 2, 3 and 4 the two constructions are
inverse to each other on objects, up to equivalence. The equivalence `i` commutes with the
constructions strictly, and the last clause says that `θ` commutes with them up to homotopy. So each
construction is fully faithful on functors, each is essentially surjective, and they are inverse to
each other. An equivalence between two quasicategories of stable quasicategories is not stated,
because the library does not have these objects.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`,
written directly on `C`, and `shift P n`, `shift Q n` are `C≥n`, `C≤n`. These are the conditions of
1.2.1.4, where they are compared with t-structures on the triangulated category `hC`. `Stable`
lists the conditions of 1.1.1.9, and `Exact` is the condition in the text before 1.1.4.1. -/
@[expose] public def HASpec.leftBoundedLeftComplete : Prop :=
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
  let LeftComplete {C : SSet.{u}} (Q : ObjectProperty C.HomotopyCategory) : Prop :=
    ∃ θ : C ⟶ completion Q, Canonical Q θ ∧ SSet.categoricalEquivalences θ
  let bounded {C : SSet.{u}} (Q : ObjectProperty C.HomotopyCategory) :
      ObjectProperty C.HomotopyCategory := fun X ↦ ∃ n : ℤ, shift Q n X
  let restrict {C : SSet.{u}} (A : C.Subcomplex) (R : ObjectProperty C.HomotopyCategory) :
      ObjectProperty (A : SSet.{u}).HomotopyCategory := fun X ↦
    R ((SSet.mapHomotopyCategory A.ι).obj X)
  let plus {C : SSet.{u}} (Q : ObjectProperty C.HomotopyCategory) : C.Subcomplex :=
    fullSubcategory C (bounded Q)
  let LeftBounded {C : SSet.{u}} (Q : ObjectProperty C.HomotopyCategory) : Prop := ∀ X, bounded Q X
  let IsStableSubcategory {C : SSet.{u}} (A : C.Subcomplex) : Prop :=
    (∃ z, IsZero C z ∧ z ∈ A.obj (op ⦋0⦌)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ → vertex σ 1 0 ∈ A.obj (op ⦋0⦌) →
      (vertex σ 0 0 ∈ A.obj (op ⦋0⦌) ↔ vertex σ 1 1 ∈ A.obj (op ⦋0⦌))
  let TExact {C D : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory)
      (P' Q' : ObjectProperty D.HomotopyCategory) (F : C ⟶ D) : Prop :=
    Exact F ∧ ∀ X, (P X → P' ((SSet.mapHomotopyCategory F).obj X)) ∧
      (Q X → Q' ((SSet.mapHomotopyCategory F).obj X))
  let functors {C D : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory)
      (P' Q' : ObjectProperty D.HomotopyCategory) : ((ihom C).obj D).Subcomplex :=
    fullSubcategory ((ihom C).obj D) fun X ↦ TExact P Q P' Q' (diagram X)
  let apply {C D : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory)
      (P' Q' : ObjectProperty D.HomotopyCategory) : C ⊗ (functors P Q P' Q' : SSet.{u}) ⟶ D :=
    uncurry (functors P Q P' Q').ι
  (∀ (C : SSet.{u}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q →
    let completed : SSet.{u} := completion Q
    let P₁ : ObjectProperty (plus Q : SSet.{u}).HomotopyCategory := restrict (plus Q) P
    let Q₁ : ObjectProperty (plus Q : SSet.{u}).HomotopyCategory := restrict (plus Q) Q
    let P₂ : ObjectProperty completed.HomotopyCategory := through Q P
    let Q₂ : ObjectProperty completed.HomotopyCategory := through Q Q
    (IsStableSubcategory (plus Q) ∧ IsStableSubcategory (plus P) ∧
      IsStableSubcategory (plus Q ⊓ plus P)) ∧
    (Stable (plus Q : SSet.{u}) ∧ IsTStructure P₁ Q₁ ∧ LeftBounded Q₁) ∧
    (Stable completed ∧ IsTStructure P₂ Q₂ ∧ LeftComplete Q₂) ∧
    (∃ i : (completion Q₁ : SSet.{u}) ⟶ completion Q,
      i ≫ (completion Q).ι = (completion Q₁).ι ≫ (ihom Z).map (plus Q).ι ∧
        SSet.categoricalEquivalences i ∧
        ∀ X, (through Q₁ P₁ X ↔ P₂ ((SSet.mapHomotopyCategory i).obj X)) ∧
          (through Q₁ Q₁ X ↔ Q₂ ((SSet.mapHomotopyCategory i).obj X))) ∧
    ∀ θ : C ⟶ completed, Canonical Q θ → TExact P Q P₂ Q₂ θ ∧
      ∃ θ₁ : (plus Q : SSet.{u}) ⟶ plus Q₂, θ₁ ≫ (plus Q₂).ι = (plus Q).ι ≫ θ ∧
        SSet.categoricalEquivalences θ₁ ∧
        ∀ X, (P₁ X ↔ restrict (plus Q₂) P₂ ((SSet.mapHomotopyCategory θ₁).obj X)) ∧
          (Q₁ X ↔ restrict (plus Q₂) Q₂ ((SSet.mapHomotopyCategory θ₁).obj X))) ∧
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory]
    (P Q : ObjectProperty C.HomotopyCategory) (P' Q' : ObjectProperty D.HomotopyCategory),
    Stable C → IsTStructure P Q → Stable D → IsTStructure P' Q' →
    let P₁ : ObjectProperty (plus Q : SSet.{u}).HomotopyCategory := restrict (plus Q) P
    let Q₁ : ObjectProperty (plus Q : SSet.{u}).HomotopyCategory := restrict (plus Q) Q
    let P₁' : ObjectProperty (plus Q' : SSet.{u}).HomotopyCategory := restrict (plus Q') P'
    let Q₁' : ObjectProperty (plus Q' : SSet.{u}).HomotopyCategory := restrict (plus Q') Q'
    let P₂ : ObjectProperty (completion Q : SSet.{u}).HomotopyCategory := through Q P
    let Q₂ : ObjectProperty (completion Q : SSet.{u}).HomotopyCategory := through Q Q
    let P₂' : ObjectProperty (completion Q' : SSet.{u}).HomotopyCategory := through Q' P'
    let Q₂' : ObjectProperty (completion Q' : SSet.{u}).HomotopyCategory := through Q' Q'
    let T : SSet.{u} := functors P Q P' Q'
    let Restricts (r : T ⟶ functors P₁ Q₁ P₁' Q₁') : Prop :=
      ((plus Q : SSet.{u}) ◁ r) ≫ apply P₁ Q₁ P₁' Q₁' ≫ (plus Q').ι =
        ((plus Q).ι ▷ T) ≫ apply P Q P' Q'
    let Completes (c : T ⟶ functors P₂ Q₂ P₂' Q₂') : Prop :=
      (Z ◁ (((completion Q : SSet.{u}) ◁ c) ≫ apply P₂ Q₂ P₂' Q₂')) ≫ uncurry (completion Q').ι =
        (α_ Z (completion Q : SSet.{u}) T).inv ≫ (uncurry (completion Q).ι ▷ T) ≫ apply P Q P' Q'
    (∃! r, Restricts r) ∧ (∃! c, Completes c) ∧
    (LeftComplete Q → LeftComplete Q' → ∀ r, Restricts r → SSet.categoricalEquivalences r) ∧
    (LeftBounded Q → LeftBounded Q' → ∀ c, Completes c → SSet.categoricalEquivalences c) ∧
    ∀ (F : C ⟶ D) (θ : C ⟶ completion Q) (θ' : D ⟶ completion Q'), TExact P Q P' Q' F →
      Canonical Q θ → Canonical Q' θ' →
      ∃ F₂ : (completion Q : SSet.{u}) ⟶ completion Q',
        F₂ ≫ (completion Q').ι = (completion Q).ι ≫ (ihom Z).map F ∧
          AreHomotopic (θ ≫ F₂) (F ≫ θ')
