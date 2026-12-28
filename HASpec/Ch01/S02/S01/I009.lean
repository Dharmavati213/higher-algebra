module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Preadditive.Basic

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero
  cylinderMappingFiber cylinderMappingFiberHomEquiv cylinderMappingFiberVertexEquiv
  cylinderMappingFiber_kanComplex)
open CartesianMonoidalCategory (fst)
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
1. For every integer `k`, an object of `C` is `k`-truncated exactly when it is zero. The source
   states that there are no nonzero truncated objects.
2. Let `x = s 0` for a family `s` of this kind, and let `n ≥ 0`. By 1.1.2.17 for the object `x[-n]`,
   the maps from `x` to `y` in `hC` are identified with `πₙ Map (x[-n], y)`. The base point `o` is
   any arrow in the class of the zero map. This is the bijection `Φ n y o`. If `x` is not zero, the
   class of the identity of `x` under `Φ` is not trivial.
3. For `k ≥ -1`, the space `Map y x` is `k`-truncated exactly when `Ext n y x` vanishes for all
   `n < -k`. Here `Ext n y x` is the set of maps from `y[-n]` to `x` in `hC`, as in 1.1.2.17, and it
   vanishes when it has only one element. The source states this for all `y` in `C≥0` together. It
   holds for each `y` in `C`.

The source only says that the identity determines a class. The conditions on `Φ` in the second
clause are added, so that this class is the intended one. For `n = 0`, the component of an arrow
corresponds to the class of the arrow in `hC`. For `n ≥ 1`, `Φ` is a homomorphism of groups. The
addition in `hC` comes from a `Preadditive` structure, which is unique because `hC` has finite
products. Finally, `Φ` is natural in `y` and in the base point. Here `Composite β g γ` says that the
pointed simplex `γ` of `Map (x[-n], z)` is a composite of the pointed simplex `β` of
`Map (x[-n], y)` with the edge `g` from `y` to `z`. It asks for a family `H` of triangles in `C`
with these sides, which is constant on the boundary of the simplex. So `Φ` sends `f` to the image
of the class of the identity under composition with `f`. It follows that for `n = 0` the conditions
determine this class, and for each `n ≥ 1` they determine it up to an automorphism of `x`. Being
nontrivial does not depend on this choice.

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
  let _ {C : SSet.{u}} [C.Quasicategory] (x y : C _⦋0⦌) : (Map x y).KanComplex :=
    cylinderMappingFiber_kanComplex x y
  let family {C : SSet.{u}} {x y : C _⦋0⦌} {n : ℕ} {o : (Map x y) _⦋0⦌}
      (β : (Map x y).PtSimplex n o) : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ C :=
    (cylinderMappingFiberHomEquiv x y β.map).val
  let Composite {C : SSet.{u}} {x y z : C _⦋0⦌} {n : ℕ} {o : (Map x y) _⦋0⦌}
      {o' : (Map x z) _⦋0⦌} (β : (Map x y).PtSimplex n o) (g : SSet.Edge y z)
      (γ : (Map x z).PtSimplex n o') : Prop :=
    ∃ H : (Δ[2] : SSet.{u}) ⊗ Δ[n] ⟶ C,
      SSet.stdSimplex.δ 2 ▷ (Δ[n] : SSet.{u}) ≫ H = family β ∧
      SSet.stdSimplex.δ 0 ▷ (Δ[n] : SSet.{u}) ≫ H = fst _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      SSet.stdSimplex.δ 1 ▷ (Δ[n] : SSet.{u}) ≫ H = family γ ∧
      ∃ T : (Δ[2] : SSet.{u}) ⟶ C,
        (Δ[2] : SSet.{u}) ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ H = fst _ _ ≫ T
  let Shifts {C : SSet.{u}} (x : C _⦋0⦌) (s : ℤ → C _⦋0⦌) : Prop :=
    (∀ k, Suspension (s k) (s (k + 1))) ∧ s 0 = x
  ∀ (C : SSet.{u}) [C.Quasicategory], Stable C →
    (∀ (x : C _⦋0⦌) (k : ℤ), IsTruncatedObject k x ↔ IsZero C x) ∧
    (∃ _ : Preadditive C.HomotopyCategory, ∀ s, Shifts (s 0) s →
      let ZeroMap {x y : C _⦋0⦌} (o : (Map x y) _⦋0⦌) : Prop :=
        SSet.HomotopyCategory.homMk (cylinderMappingFiberVertexEquiv x y o) = 0
      ∃ Φ : ∀ (n : ℕ) (y : C _⦋0⦌) (o : (Map (s (-n)) y) _⦋0⦌), ZeroMap o →
          ((SSet.HomotopyCategory.mk (s 0) ⟶ SSet.HomotopyCategory.mk y) ≃
            SimplicialHomotopyGroup (Map (s (-n)) y) n o),
        (∀ y o h (β : (Map (s 0) y).PtSimplex 0 o), (Φ 0 y o h).symm (.mk β) =
          SSet.HomotopyCategory.homMk
            (cylinderMappingFiberVertexEquiv _ _ (SSet.yonedaEquiv β.map))) ∧
        (∀ (n : ℕ) y o h f g, Φ (n + 1) y o h (f + g) = Φ (n + 1) y o h f * Φ (n + 1) y o h g) ∧
        (∀ (n : ℕ) y z o o' h h' β γ (g : SSet.Edge y z), Composite β g γ →
          (Φ n z o' h').symm (.mk γ) =
            (Φ n y o h).symm (.mk β) ≫ SSet.HomotopyCategory.homMk g) ∧
        (¬ IsZero C (s 0) → ∀ n o h, Φ n (s 0) o h (𝟙 _) ≠ 1)) ∧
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
