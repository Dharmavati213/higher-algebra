module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.CartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero opEdgeMap)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.2.1.20 (p. 46). The remark says that the notions and results on left
completions have duals, for right completions and right completeness. It gives no details. They are
written out here for a stable quasicategory `C` with a t-structure.

The right completion `cocompletion P` is a full subcategory of `Fun(Z, C)`, where `Z` is the nerve
of the ordered set of integers. Its objects are the functors `F` such that `F n` lies in `C≥-n`
and, for `m ≤ n`, the map `F m ⟶ F n` exhibits `F m` as `τ≥-m (F n)`. The last condition is the one
of 1.2.1.17 in the opposite quasicategory. `Cocanonical P θ` says that there are maps `θ x n ⟶ x`,
natural in `x` and `n`, that exhibit `θ x n` as `τ≥-n x`. `C` is right complete if such a `θ` is an
equivalence. `minus` is `C⁻`, the full subcategory on the union of all `C≥n`.

1. Duality. The opposite of `C` is stable, and the classes of the t-structure change places. The
   opposite of the right completion of `C` is isomorphic to the left completion of the opposite of
   `C`. The isomorphism `e` takes a functor `F` to its opposite, composed with the negation `ν` of
   `Z`. Here `ν` is an isomorphism from the opposite of `Z` to `Z`, and it is determined by its
   values on the integers. The equation for `e` compares two maps from the opposite of
   `Z × completed` to the opposite of `C`. One is the opposite of `(n, F) ↦ F n`, and the other is
   `(n, F) ↦ (e F) (-n)`. This is an equation in all simplicial degrees, and it determines `e`. `C`
   is right complete exactly when its opposite is left complete. So all of 1.2.1.17 to 1.2.1.19 can
   be applied to the opposite of `C`. The first clause of 1.2.1.17, on sections, and the second part
   of 1.2.1.18, on functors, are only covered in this way.
2. The right completion is stable. The functors with values in `C≥0` and in `C≤0` form a t-structure
   on it, and it is right complete.
3. Functors `θ` as above exist, and any two are equivalent. Every one is exact and maps `C≥0` to the
   class `≥0` and `C≤0` to the class `≤0` of the completion. It restricts to equivalences from `C≥0`
   to the class `≥0`, and from `C⁻` to the subcategory `⁻`, of the completion.
4. `C⁻` is stable with the restricted t-structure, and it is right bounded, so every object of it
   lies in some class `≥n`. Its inclusion in `C` induces an equivalence `i` of right completions.
   This `i` and the equivalence on `C⁻` in 3 preserve and detect the two classes of the
   t-structures.
5. Suppose that `C` has countable coproducts and that `C≤0` is stable under them. Then `C` is right
   complete if and only if every object that lies in `C≤n` for all integers `n` is a zero object.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`,
written directly on `C`, and `shift P n`, `shift Q n` are `C≥n`, `C≤n`. These are the conditions of
1.2.1.4, where they are compared with t-structures on the triangulated category `hC`. `Stable`
lists the conditions of 1.1.1.9, and `completion`, `Canonical` and `LeftComplete` are as in
1.2.1.17 and 1.2.1.18. `Exact` is the condition before 1.1.4.1. -/
@[expose] public def HASpec.rightCompletion : Prop :=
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
  let bounded {C : SSet.{u}} (Q : ObjectProperty C.HomotopyCategory) :
      ObjectProperty C.HomotopyCategory := fun X ↦ ∃ n : ℤ, shift Q n X
  let restrict {C : SSet.{u}} (A : C.Subcomplex) (R : ObjectProperty C.HomotopyCategory) :
      ObjectProperty (A : SSet.{u}).HomotopyCategory := fun X ↦
    R ((SSet.mapHomotopyCategory A.ι).obj X)
  let opposite {C : SSet.{u}} (R : ObjectProperty C.HomotopyCategory) :
      ObjectProperty C.op.HomotopyCategory := fun X ↦
    R (SSet.HomotopyCategory.mk (SSet.opObjEquiv (SSet.HomotopyCategory.objEquiv X)))
  let IsCotower {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) (F : Z ⟶ C) : Prop :=
    (∀ n, shift P (-n) (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (point n)))) ∧
    ∀ (m n : ℤ) (h : m ≤ n),
      IsLocalizationMorphism (opposite (shift P (-m))) (opEdgeMap (arrow m n h ≫ F))
  let cocompletion {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) :
      ((ihom Z).obj C).Subcomplex :=
    fullSubcategory ((ihom Z).obj C) fun X ↦ IsCotower P (diagram X)
  let cothrough {C : SSet.{u}} (P R : ObjectProperty C.HomotopyCategory) :
      ObjectProperty (cocompletion P : SSet.{u}).HomotopyCategory := fun X ↦
    SSet.Subcomplex.range (diagram ((SSet.mapHomotopyCategory (cocompletion P).ι).obj X)) ≤
      fullSubcategory C R
  let Cocanonical {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
      (θ : C ⟶ cocompletion P) : Prop :=
    ∃ η : SSet.Homotopy (uncurry (θ ≫ (cocompletion P).ι)) (snd Z C), ∀ (n : ℤ) (x : C _⦋0⦌),
      IsLocalizationMorphism (opposite (shift P (-n)))
        (opEdgeMap (lift (SSet.const (point n, x)) (𝟙 Δ[1]) ≫ η.h))
  let TExact {C D : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory)
      (P' Q' : ObjectProperty D.HomotopyCategory) (F : C ⟶ D) : Prop :=
    Exact F ∧ ∀ X, (P X → P' ((SSet.mapHomotopyCategory F).obj X)) ∧
      (Q X → Q' ((SSet.mapHomotopyCategory F).obj X))
  let RightBounded {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) : Prop := ∀ X, bounded P X
  let RightComplete {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) : Prop :=
    ∃ θ : C ⟶ cocompletion P, Cocanonical P θ ∧ SSet.categoricalEquivalences θ
  ∀ (C : SSet.{u}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q →
    let completed : SSet.{u} := cocompletion P
    let P₂ : ObjectProperty completed.HomotopyCategory := cothrough P P
    let Q₂ : ObjectProperty completed.HomotopyCategory := cothrough P Q
    let minus : C.Subcomplex := fullSubcategory C (bounded P)
    let P₁ : ObjectProperty (minus : SSet.{u}).HomotopyCategory := restrict minus P
    let Q₁ : ObjectProperty (minus : SSet.{u}).HomotopyCategory := restrict minus Q
    (Stable C.op ∧ IsTStructure (opposite Q) (opposite P) ∧
      (∀ n : ℤ, shift (opposite P) n = opposite (shift P (-n)) ∧
        shift (opposite Q) n = opposite (shift Q (-n))) ∧
      (∃ ν : Z.op ≅ Z,
        (∀ n : ℤ, ν.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (point n)) = point (-n)) ∧
        ∃ e : completed.op ≅ completion (opposite P),
          SSet.opFunctor.map (uncurry (cocompletion P).ι) =
            lift (SSet.opFunctor.map (fst Z completed) ≫ ν.hom)
                (SSet.opFunctor.map (snd Z completed)) ≫
              uncurry (e.hom ≫ (completion (opposite P)).ι)) ∧
      (RightComplete P ↔ LeftComplete (opposite P))) ∧
    (Stable completed ∧ IsTStructure P₂ Q₂ ∧ RightComplete P₂) ∧
    ((∃ θ : C ⟶ completed, Cocanonical P θ) ∧
      (∀ θ θ' : C ⟶ completed, Cocanonical P θ → Cocanonical P θ' → AreHomotopic θ θ') ∧
      ∀ θ : C ⟶ completed, Cocanonical P θ → TExact P Q P₂ Q₂ θ ∧
        (∃ θ₀ : (fullSubcategory C P : SSet.{u}) ⟶ fullSubcategory completed P₂,
          θ₀ ≫ (fullSubcategory completed P₂).ι = (fullSubcategory C P).ι ≫ θ ∧
            SSet.categoricalEquivalences θ₀) ∧
        ∃ θ₁ : (minus : SSet.{u}) ⟶ fullSubcategory completed (bounded P₂),
          θ₁ ≫ (fullSubcategory completed (bounded P₂)).ι = minus.ι ≫ θ ∧
            SSet.categoricalEquivalences θ₁ ∧
            ∀ X, (P₁ X ↔ restrict (fullSubcategory completed (bounded P₂)) P₂
                ((SSet.mapHomotopyCategory θ₁).obj X)) ∧
              (Q₁ X ↔ restrict (fullSubcategory completed (bounded P₂)) Q₂
                ((SSet.mapHomotopyCategory θ₁).obj X))) ∧
    ((Stable (minus : SSet.{u}) ∧ IsTStructure P₁ Q₁ ∧ RightBounded P₁) ∧
      ∃ i : (cocompletion P₁ : SSet.{u}) ⟶ completed,
        i ≫ (cocompletion P).ι = (cocompletion P₁).ι ≫ (ihom Z).map minus.ι ∧
          SSet.categoricalEquivalences i ∧
          ∀ X, (cothrough P₁ P₁ X ↔ P₂ ((SSet.mapHomotopyCategory i).obj X)) ∧
            (cothrough P₁ Q₁ X ↔ Q₂ ((SSet.mapHomotopyCategory i).obj X))) ∧
    ((∀ (J : Type u) [Countable J] (q : (SimplicialObject.const (Type u)).obj J ⟶ C),
        ∃ p : simplicialJoin ((SimplicialObject.const (Type u)).obj J) (Δ[0] : SSet.{u}) ⟶ C,
          IsColimitDiagram p ∧ simplicialJoinInl _ _ ≫ p = q) →
      (∀ (J : Type u) [Countable J]
        (p : simplicialJoin ((SimplicialObject.const (Type u)).obj J) (Δ[0] : SSet.{u}) ⟶ C),
        IsColimitDiagram p →
          SSet.Subcomplex.range (simplicialJoinInl _ _ ≫ p) ≤ fullSubcategory C Q →
            SSet.Subcomplex.range p ≤ fullSubcategory C Q) →
      (RightComplete P ↔ ∀ x : C _⦋0⦌,
        (∀ n : ℤ, shift Q n (SSet.HomotopyCategory.mk x)) → IsZero C x))
