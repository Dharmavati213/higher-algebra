module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero
  cylinderMappingFiber cylinderMappingFiberVertexEquiv)
open scoped Simplicial

universe u

/-- Higher Algebra, Warning 1.2.1.9 (p. 39). The source warns that the truncation functors of a
t-structure are not those of HTT, Section 5.5.6, and then compares the two notions. Here `C` is a
stable quasicategory. `IsTruncatedObject k x` is HTT, Definition 5.5.6.1, and `truncatedObjects k`
is the full subcategory of these objects. `Map y x` is the simplicial set of arrows from `y` to `x`
with fixed ends. In the library the condition for `k ≤ -2` is that the mapping spaces are
contractible. For `k = -1` it is that they are empty or contractible. `Shifts x s` says that `s` is
a family of successive suspensions with `s 0 = x`, so `s n` is a model of `x[n]`.

The first three clauses do not use a t-structure.
1. An object of `C` is truncated, for some `k`, exactly when it is zero. The source states that
   there are no nonzero truncated objects.
2. If `x` is not zero, the identity of `x` gives a nontrivial class in `πₙ Map (x[-n], x)` for every
   `n ≥ 0`. The base point is any arrow in the class of the zero map. The class is taken under a
   bijection `Φ` from the endomorphisms of `x` in `hC` to this homotopy group, which sends the zero
   map to the trivial class. The source does not describe the bijection, and the statement only says
   that one exists. The natural one is the subject of 1.1.2.17.
3. For `k ≥ -1`, the space `Map y x` is `k`-truncated exactly when `Ext n y x` vanishes for all
   `n < -k`. Here `Ext n y x` is the set of maps from `y[-n]` to `x` in `hC`, as in 1.1.2.17, and it
   vanishes when it has only one element. The source states this for all `y` in `C≥0` together. It
   holds for each `y` in `C`.

The other clauses are about a t-structure on `C`.
4. For `k ≥ -1`, an object `x` of `C` lies in `C≤k` exactly when `Map y x` is `k`-truncated for all
   `y` in `C≥0`.
5. For `k ≥ -2`, an object of `C≥0` is `k`-truncated as an object of `C≥0` exactly when it lies in
   `C≤k`. The source does not name the range of `k`. This is the range of the definition in HTT.
6. The two notations agree on `C≥0`. For `k ≥ -2`, the functor `τ≤k` of 1.2.1.7 restricts to a
   functor from `C≥0` to the full subcategory of `k`-truncated objects of `C≥0`, and the restriction
   is a left adjoint of the inclusion.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`,
written directly on `C`, and `shift P n`, `shift Q n` are `C≥n`, `C≤n`. These are the conditions of
1.2.1.4, where they are compared with t-structures on the triangulated category `hC`. `Stable` lists
the conditions of 1.1.1.9. -/
@[expose] public def HASpec.truncatedObjects : Prop :=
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
  let Map {C : SSet.{u}} (x y : C _⦋0⦌) : SSet.{u} := cylinderMappingFiber x y
  let ZeroMap {C : SSet.{u}} {x y : C _⦋0⦌}
      (f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) : Prop :=
    ∃ z, IsZero C z ∧ ∃ (a : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk z)
      (b : SSet.HomotopyCategory.mk z ⟶ SSet.HomotopyCategory.mk y), f = a ≫ b
  let Shifts {C : SSet.{u}} (x : C _⦋0⦌) (s : ℤ → C _⦋0⦌) : Prop :=
    (∀ k, Suspension (s k) (s (k + 1))) ∧ s 0 = x
  ∀ (C : SSet.{u}) [C.Quasicategory], Stable C →
    (∀ (x : C _⦋0⦌) (k : ℤ), IsTruncatedObject k x ↔ IsZero C x) ∧
    (∀ x : C _⦋0⦌, ¬ IsZero C x → ∀ s, Shifts x s → ∀ (n : ℕ) (o : (Map (s (-n)) x) _⦋0⦌),
      ZeroMap (SSet.HomotopyCategory.homMk (cylinderMappingFiberVertexEquiv _ _ o)) →
        ∃ Φ : (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk x) ≃
            SimplicialHomotopyGroup (Map (s (-n)) x) n o,
          (∀ f, ZeroMap f → Φ f = 1) ∧ Φ (𝟙 _) ≠ 1) ∧
    (∀ (x y : C _⦋0⦌) (k : ℤ), -1 ≤ k → (IsHomotopyTruncated k (Map y x) ↔
      ∀ s, Shifts y s → ∀ n : ℤ, n < -k →
        Subsingleton (SSet.HomotopyCategory.mk (s (-n)) ⟶ SSet.HomotopyCategory.mk x))) ∧
    ∀ P Q : ObjectProperty C.HomotopyCategory, IsTStructure P Q →
      let below (n : ℤ) : C.Subcomplex := fullSubcategory C (shift Q n)
      let above (n : ℤ) : C.Subcomplex := fullSubcategory C (shift P n)
      (∀ (x : C _⦋0⦌) (k : ℤ), -1 ≤ k → (x ∈ (below k).obj (op ⦋0⦌) ↔
        ∀ y ∈ (above 0).obj (op ⦋0⦌), IsHomotopyTruncated k (Map y x))) ∧
      ∀ k : ℤ, -2 ≤ k →
        (∀ x : (above 0 : SSet.{u}) _⦋0⦌,
          IsTruncatedObject k x ↔ (x : C _⦋0⦌) ∈ (below k).obj (op ⦋0⦌)) ∧
        ∀ τ : C ⟶ below k, IsQuasicategoryLeftAdjoint τ (below k).ι →
          let truncated := HigherToposTheory.truncatedObjects k (above 0 : SSet.{u})
          ∃ τ' : (above 0 : SSet.{u}) ⟶ truncated,
            (τ' ≫ truncated.ι) ≫ (above 0).ι = (above 0).ι ≫ τ ≫ (below k).ι ∧
              IsQuasicategoryLeftAdjoint τ' truncated.ι
