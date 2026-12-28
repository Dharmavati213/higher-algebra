module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AdjunctionUnitTransformation AreHomotopic IsCocartesianEdge
  IsCocartesianFibration IsEquivalenceEdge IsPullbackSquare IsPushoutSquare
  IsQuasicategoryLeftAdjoint fullSubcategory nerveEdge squareShapeVertex)
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge squareTopEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsPointed IsZero
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Example 2.2.1.10. Let `q : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category whose
underlying ∞-category `C` is stable, with a t-structure given by the classes `A one` and `B one`
that is compatible with the tensor product as in Example 2.2.1.3. `connective` is the symmetric
monoidal ∞-category of that example, and `i` is its inclusion in `X`. For every integer `n` let
`truncated n` be `(C≥0)≤n`, as a full subcategory of `C`, and let `D n` be the full subcategory of
`connective` on the finite sums of its objects.

* The truncation functors `τ≤n` on `C≥0` are compatible with the symmetric monoidal structure. They
  exist by Proposition 2.2.1.8.
* `D n` is a symmetric monoidal ∞-category with underlying ∞-category `(C≥0)≤n`. There is a left
  adjoint `F` of the inclusion of `D n` in `connective`, over `N(Fin∗)`. Every such `F` is a
  symmetric monoidal functor, and on underlying ∞-categories it is `τ≤n`. This describes the
  inherited structure: the tensor product is computed in `C≥0` and then truncated.
* For `n = 0` the underlying ∞-category is the heart. It is equivalent to the nerve of its homotopy
  category, by the canonical map.
* The homotopy category of the heart has a symmetric monoidal structure in the classical sense. It
  is the one given by `D 0`, and `isClassical` says this.

`isClassical` uses maps in the homotopy category of `D 0`. A map `a` from `s` to an object `x` of
the heart that lies over `f : ⟨n⟩ ⟶ ⟨1⟩` is an operation whose inputs are the terms of `s` with
`f = 1`. For two maps `a : s ⟶ x` and `b : s ⟶ y` with disjoint inputs there is a map
`m a b : s ⟶ x ⊗ y`, and `η s : s ⟶ 𝟙` has no inputs. They are natural. For pairs whose inputs are
not disjoint `m a b` is an arbitrary map, about which nothing is said. Such a map exists because the
heart has zero maps. If `s` is the sum of `x` and `y` and `a`, `b` are the projections, then `m a b`
is coCartesian, so `x ⊗ y` is the tensor product of `D 0`. The same is said for the unit. The
braiding exchanges `m a b` and `m b a`, the associator takes `m (m a b) c` to `m a (m b c)`, and the
unitors take `m (η s) a` and `m a (η s)` to `a`. Since the maps out of a coCartesian map that lie
over a given map are determined by their composites with it, `m` and `η` determine the tensor
product of maps and the associativity, unit and symmetry isomorphisms. Another choice of `m` and `η`
gives an isomorphic symmetric monoidal structure.

The source does not say which `n` are meant. The statement is for every integer. For `n < 0` the
category `(C≥0)≤n` consists of zero objects. `truncation` says that a functor is the restriction to
`C≥0` of a functor `τ≤n` of 1.2.1.7. `reflection` is the condition of Proposition 2.2.1.9. The
families `A`, `B` and `τ` are indexed by the objects of `N(Fin∗)`, and only the values at `⟨1⟩` are
used.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. The assumption that `X` is a
quasicategory is automatic for a coCartesian fibration. -/
def truncatedConnectiveMonoidal : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let preserves {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X ⟶ Y) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)
  let isMonoidal {X Y O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (q : Y ⟶ O)
      (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ isOperadMap (p ≫ r) (q ≫ r) F ∧ preserves p q F
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let isSum {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)
  let sums {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) (D : X _⦋0⦌ → Prop) : X.Subcomplex :=
    fullSubcategory X fun x ↦ ∃ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌)
      (e : ∀ i, Edge (HomotopyCategory.objEquiv x) (z i)), isSum q z _ e ∧ ∀ i, D (z i)
  let induced {X O : SSet.{u}} (p : X ⟶ O) {T T' : O _⦋0⦌} (g : Edge T T')
      (F : fiber p T ⟶ fiber p T') : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p T ∧ ι₁ ≫ H = F ≫ inc p T' ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isTensor {X O : SSet.{u}} (p : X ⟶ O) {N : FinitePointed.{u}}
      {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∃ (F : ∀ i, fiber p T ⟶ fiber p (T' i)) (L : fiber p T ⟶ fiber p U),
      (∀ i, induced p (g i) (F i)) ∧ induced p f L ∧ AreHomotopic (Pi.lift F ≫ G) L
  let forTensor {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (Q : ∀ {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {U : O _⦋0⦌},
        ((∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) → Prop) : Prop :=
    ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
      (g : ∀ i, Edge T (T' i)) (f : Edge T U), isSum r T' T g →
        r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) → ∃ G, isTensor p g f G ∧ Q G
  let carries {X O : SSet.{u}} {p : X ⟶ O} (A : ∀ T, ObjectProperty (fiber p T).HomotopyCategory)
      {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {U : O _⦋0⦌}
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∀ c : (∏ᶜ fun i ↦ fiber p (T' i)) _⦋0⦌,
      (∀ i, A (T' i) (HomotopyCategory.mk ((Pi.π (fun i ↦ fiber p (T' i)) i).app (op ⦋0⦌) c))) →
        A U (HomotopyCategory.mk (G.app (op ⦋0⦌) c))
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
      P (HomotopyCategory.mk (s 0)) ∧ HomotopyCategory.mk (s n) = X
  let IsTStructure {C : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (HomotopyCategory.mk (vertex σ 0 0)) ∧ shift Q (-1) (HomotopyCategory.mk (vertex σ 1 1))
  let Exact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
  let exactInEach {J : Type u} {C : J → SSet.{u}} {E : SSet.{u}} (G : ∏ᶜ C ⟶ E) : Prop :=
    ∀ (i : J) (s : C i ⟶ ∏ᶜ C), s ≫ Pi.π C i = 𝟙 _ →
      (∀ j, j ≠ i → ∃ c, s ≫ Pi.π C j = SSet.const c) → Exact (s ≫ G)
  let compatibleT {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (A B : ∀ T, ObjectProperty (fiber p T).HomotopyCategory) : Prop :=
    (∀ T, r.app (op ⦋0⦌) T = one → Stable (fiber p T) ∧ IsTStructure (A T) (B T)) ∧
      (forTensor r p fun G ↦ exactInEach G) ∧ forTensor r p fun G ↦ carries A G
  let onFiber {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (F : Y ⟶ X) (h : F ≫ p = q) (T : S _⦋0⦌) :
      fiber q T ⟶ fiber p T :=
    pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
      (by rw [Category.assoc, h, pullback.condition])
  let connective {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (A : ∀ T, ObjectProperty (fiber p T).HomotopyCategory) : X.Subcomplex :=
    fullSubcategory X fun x ↦ ∀ (y : X _⦋0⦌) (e : Edge (HomotopyCategory.objEquiv x) y),
      inertEdge (p ≫ r) (SSet.yonedaEquiv.symm e.edge) →
        ∀ (T : O _⦋0⦌) (c : (fiber p T) _⦋0⦌), r.app (op ⦋0⦌) T = one →
          (inc p T).app (op ⦋0⦌) c = y → A T (HomotopyCategory.mk c)
  let truncation {X O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}
      {A : ∀ T, ObjectProperty (fiber p T).HomotopyCategory}
      (B : ∀ T, ObjectProperty (fiber p T).HomotopyCategory) (n : ℤ) (T : O _⦋0⦌)
      (τ : fiber ((connective r p A).ι ≫ p) T ⟶ fiber ((connective r p A).ι ≫ p) T) : Prop :=
    let below : (fiber p T).Subcomplex := fullSubcategory (fiber p T) (shift (B T) n)
    ∃ t : fiber p T ⟶ below, IsQuasicategoryLeftAdjoint t below.ι ∧
      τ ≫ onFiber (connective r p A).ι rfl T = onFiber (connective r p A).ι rfl T ≫ t ≫ below.ι
  let isLocalEquivalence {C : SSet.{u}} (L : C ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
    IsEquivalenceEdge (g ≫ L)
  let respects {X O : SSet.{u}} {p : X ⟶ O} (L : ∀ T : O _⦋0⦌, fiber p T ⟶ fiber p T)
      {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {U : O _⦋0⦌}
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∀ g : ∀ i, (Δ[1] : SSet.{u}) ⟶ fiber p (T' i),
      (∀ i, isLocalEquivalence (L (T' i)) (g i)) → isLocalEquivalence (L U) (Pi.lift g ≫ G)
  let compatible {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (L : ∀ T : O _⦋0⦌, fiber p T ⟶ fiber p T) : Prop :=
    forTensor r p fun G ↦ respects L G
  let reflection {X O : SSet.{u}} [X.Quasicategory] (p : X ⟶ O) (D : X.Subcomplex) (L : X ⟶ D)
      (α : AdjunctionUnitTransformation L D.ι) : Prop :=
    L ≫ D.ι ≫ p = p ∧ α.h ≫ p = fst _ _ ≫ p ∧ α.IsUnit
  -- The symmetric monoidal structure on the homotopy category of `H` given by `e`.
  let isClassical {E H : SSet.{u}} (e : E ⟶ FinitePointed.nerve.{u}) (U : H ⟶ E)
      [MonoidalCategory H.HomotopyCategory] [SymmetricCategory H.HomotopyCategory] : Prop :=
    let u : H.HomotopyCategory ⥤ E.HomotopyCategory := mapHomotopyCategory U
    let over {a b : E.HomotopyCategory} (φ : a ⟶ b) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      ∃ ε : Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        φ = HomotopyCategory.homMk ε ∧ e.app (op ⦋1⦌) ε.edge = ComposableArrows.mk₁ f
    let cocartesian {a b : E.HomotopyCategory} (φ : a ⟶ b) : Prop :=
      ∃ ε : Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        φ = HomotopyCategory.homMk ε ∧ IsCocartesianEdge e (SSet.yonedaEquiv.symm ε.edge)
    let zero (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨fun _ ↦ none, rfl⟩
    let join {N : FinitePointed.{u}} (f g : N ⟶ FinitePointed.obj 1) : N ⟶ FinitePointed.obj 1 :=
      ⟨fun x ↦ (f.toFun x).or (g.toFun x), by rw [f.map_point, g.map_point]; rfl⟩
    let disjoint {N : FinitePointed.{u}} (f g : N ⟶ FinitePointed.obj 1) : Prop :=
      ∀ x, f.toFun x = none ∨ g.toFun x = none
    ∃ (m : ∀ {s : E.HomotopyCategory} {x y : H.HomotopyCategory},
        (s ⟶ u.obj x) → (s ⟶ u.obj y) → (s ⟶ u.obj (x ⊗ y)))
      (η : ∀ s : E.HomotopyCategory, s ⟶ u.obj (𝟙_ H.HomotopyCategory)),
      (∀ (N : FinitePointed.{u}) (f g : N ⟶ FinitePointed.obj 1), disjoint f g →
        ∀ (s : E.HomotopyCategory) (x y : H.HomotopyCategory) (a : s ⟶ u.obj x) (b : s ⟶ u.obj y),
          over a f → over b g → over (m a b) (join f g) ∧
          (∀ (t : E.HomotopyCategory) (k : t ⟶ s), k ≫ m a b = m (k ≫ a) (k ≫ b)) ∧
          (∀ (x' y' : H.HomotopyCategory) (φ : x ⟶ x') (ψ : y ⟶ y'),
            m a b ≫ u.map (φ ⊗ₘ ψ) = m (a ≫ u.map φ) (b ≫ u.map ψ)) ∧
          m a b ≫ u.map (β_ x y).hom = m b a ∧
          ∀ h : N ⟶ FinitePointed.obj 1, disjoint f h → disjoint g h →
            ∀ (z : H.HomotopyCategory) (c : s ⟶ u.obj z), over c h →
              m (m a b) c ≫ u.map (α_ x y z).hom = m a (m b c)) ∧
      (∀ (s : E.HomotopyCategory) (x y : H.HomotopyCategory) (a : s ⟶ u.obj x) (b : s ⟶ u.obj y),
        over a (ρ (FinitePointed.obj 2) ⟨0⟩) → over b (ρ (FinitePointed.obj 2) ⟨1⟩) →
          cocartesian a → cocartesian b → cocartesian (m a b)) ∧
      (∀ (N : FinitePointed.{u}) (s : E.HomotopyCategory), over (𝟙 s) (𝟙 N) → over (η s) (zero N) ∧
        (N = FinitePointed.obj 0 → cocartesian (η s)) ∧
        (∀ (t : E.HomotopyCategory) (k : t ⟶ s), k ≫ η s = η t) ∧
        ∀ (f : N ⟶ FinitePointed.obj 1) (x : H.HomotopyCategory) (a : s ⟶ u.obj x), over a f →
          m (η s) a ≫ u.map (λ_ x).hom = a ∧ m a (η s) ≫ u.map (ρ_ x).hom = a)
  ∀ (X : SSet.{u}) [X.Quasicategory] (q : X ⟶ FinitePointed.nerve.{u}),
    isOperadCocartesianFibration (𝟙 _) q →
    ∀ A B : ∀ T, ObjectProperty (fiber q T).HomotopyCategory, compatibleT (𝟙 _) q A B →
      let C : SSet.{u} := fiber q one
      let i : (connective (𝟙 _) q A : SSet.{u}) ⟶ X := (connective (𝟙 _) q A).ι
      let truncated (n : ℤ) : C.Subcomplex := fullSubcategory C (A one ⊓ shift (B one) n)
      let D (n : ℤ) : (connective (𝟙 _) q A : SSet.{u}).Subcomplex := sums (i ≫ q) fun x ↦
        ∃ c ∈ (truncated n).obj (op ⦋0⦌), (inc q one).app (op ⦋0⦌) c = i.app (op ⦋0⦌) x
      let structureMap (n : ℤ) : (D n : SSet.{u}) ⟶ FinitePointed.nerve.{u} := (D n).ι ≫ i ≫ q
      let underlying (n : ℤ) (U : (truncated n : SSet.{u}) ⟶ D n) : Prop :=
        U ≫ (D n).ι ≫ i = (truncated n).ι ≫ inc q one ∧
          IsPullback U (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (structureMap n)
            (SSet.const one : (Δ[0] : SSet.{u}) ⟶ _)
      (∀ n : ℤ,
        (∀ τ : ∀ T, fiber (i ≫ q) T ⟶ fiber (i ≫ q) T,
          truncation (r := 𝟙 _) (A := A) B n one (τ one) → compatible (𝟙 _) (i ≫ q) τ) ∧
        (∃ _ : (D n : SSet.{u}).Quasicategory,
          isOperadCocartesianFibration (𝟙 _) (structureMap n)) ∧
        (∃ U, underlying n U) ∧
        ∃ _ : (connective (𝟙 _) q A : SSet.{u}).Quasicategory,
          (∃ F α, reflection (i ≫ q) (D n) F α) ∧ ∀ F α, reflection (i ≫ q) (D n) F α →
            isMonoidal (𝟙 _) (i ≫ q) (structureMap n) F ∧
            ∀ (h : (F ≫ (D n).ι) ≫ i ≫ q = i ≫ q) (τ : fiber (i ≫ q) one ⟶ fiber (i ≫ q) one),
              truncation (r := 𝟙 _) (A := A) B n one τ →
                AreHomotopic (onFiber (F ≫ (D n).ι) h one) τ) ∧
      truncated 0 = fullSubcategory C (A one ⊓ B one) ∧
      categoricalEquivalences (nerveAdjunction.unit.app (truncated 0 : SSet.{u})) ∧
      ∀ U, underlying 0 U → ∃ (_ : MonoidalCategory (truncated 0 : SSet.{u}).HomotopyCategory)
        (_ : SymmetricCategory (truncated 0 : SSet.{u}).HomotopyCategory),
          isClassical (structureMap 0) U

end HASpec
