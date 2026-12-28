module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.1.3.7. Let `r : O ⟶ N(Fin∗)` be an ∞-operad and let `p : X ⟶ O` and
`q : Y ⟶ O` be coCartesian fibrations of ∞-operads. An `O`-monoidal functor is a map of ∞-operads
`X ⟶ Y` over `O` that carries `p`-coCartesian edges to `q`-coCartesian edges. This is `isMonoidal`
below. The ∞-category `Fun⊗_O(X, Y)` is the full subcategory of `Fun_O(X, Y)` on these functors.
This is `Mon` below.

The source takes the functor from `Alg_X(Y)`, whose objects are only maps over `N(Fin∗)`, and then
forms a full subcategory of `Fun_O(X, Y)`. So the functor is meant to be a map over `O`, and this is
a condition in `isMonoidal`.

The definition prints no claim. The claims below are added checks.
* The vertices of `Mon` are exactly the `O`-monoidal functors. The condition is invariant under
  equivalence in `Fun_O(X, Y)`, and `Mon` is a quasicategory.
* `Mon` is contained in `Alg_{X/O}(Y)`, the full subcategory of Definition 2.1.3.1.
* A map over `O` that carries `p`-coCartesian edges to `q`-coCartesian edges is automatically a map
  of ∞-operads. So `Mon` is also the full subcategory on the maps that preserve coCartesian edges.
* For `O = N(Fin∗)` let `p` and `q` be symmetric monoidal ∞-categories. `Sym p q` is the full
  subcategory of `Fun_{N(Fin∗)}(X, Y)` on the objects of `Alg_X(Y)`, in the sense of Definition
  2.1.2.7, that preserve coCartesian edges. These are the symmetric monoidal functors, and `Sym p q`
  is `Fun⊗(X, Y)`. It is `Mon` for the ∞-operad `N(Fin∗)` with the identity as structure map.

The simplicial set `Fun p q` of maps over `O` is the library object `overMappingSpace`, the strict
fiber of `Fun(X, Y) ⟶ Fun(X, O)` over `p`. The library construction `fullSubcategory` keeps the
simplices all of whose vertices satisfy a condition.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of `N(Fin∗)` given by
`f`. The assumption that `X` and `Y` are quasicategories is automatic for coCartesian fibrations. -/
def operadMonoidalFunctors : Prop :=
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
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (Fun α p).Subcomplex :=
    fullSubcategory (Fun α p) fun F ↦
      isOperadMap (α ≫ r) (p ≫ r) (map (HomotopyCategory.objEquiv F))
  let preserves {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X ⟶ Y) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)
  let isMonoidal {X Y O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (q : Y ⟶ O)
      (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ isOperadMap (p ≫ r) (q ≫ r) F ∧ preserves p q F
  let MonProp {X Y O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (q : Y ⟶ O) :
      ObjectProperty (Fun p q).HomotopyCategory :=
    fun F ↦ isMonoidal r p q (map (HomotopyCategory.objEquiv F))
  let Mon {X Y O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (q : Y ⟶ O) :
      (Fun p q).Subcomplex :=
    fullSubcategory (Fun p q) (MonProp r p q)
  let Sym {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u}) :
      (Fun p q).Subcomplex :=
    fullSubcategory (Fun p q) fun F ↦ isOperadMap p q (map (HomotopyCategory.objEquiv F)) ∧
      preserves p q (map (HomotopyCategory.objEquiv F))
  (∀ (O X Y : SSet.{u}) [O.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (q : Y ⟶ O), isInfinityOperad O r →
      isOperadCocartesianFibration r p → isOperadCocartesianFibration r q →
      (∀ F : X ⟶ Y, isMonoidal r p q F ↔ ∃ A ∈ (Mon r p q).obj (op ⦋0⦌), map A = F) ∧
      (MonProp r p q).IsClosedUnderIsomorphisms ∧ (Mon r p q : SSet.{u}).Quasicategory ∧
      Mon r p q ≤ AlgOver r p q ∧
      (∀ F : X ⟶ Y, F ≫ q = p → preserves p q F → isOperadMap (p ≫ r) (q ≫ r) F) ∧
      Mon r p q =
        fullSubcategory (Fun p q) fun F ↦ preserves p q (map (HomotopyCategory.objEquiv F))) ∧
  isInfinityOperad FinitePointed.nerve.{u} (𝟙 _) ∧
  ∀ (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}), isOperadCocartesianFibration (𝟙 _) p →
      isOperadCocartesianFibration (𝟙 _) q → Sym p q = Mon (𝟙 _) p q

end HASpec
