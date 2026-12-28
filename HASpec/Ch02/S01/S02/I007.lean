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
open HigherToposTheory (IsCocartesianEdge fullSubcategory nerveEdge overMappingSpace
  overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.1.2.7. Let `p : X ⟶ N(Fin∗)` and `q : Y ⟶ N(Fin∗)` be ∞-operads.
A map `F : X ⟶ Y` of simplicial sets is an ∞-operad map when it is a map over `N(Fin∗)` and carries
inert edges to inert edges. This is `isOperadMap` below. The ∞-category `Alg_X(Y)` is the full
subcategory of `Fun_{N(Fin∗)}(X, Y)` spanned by the ∞-operad maps. This is `Alg` below.

The simplicial set `Fun_{N(Fin∗)}(X, Y)` is the library object `overMappingSpace`, the strict fiber
of `Fun(X, Y) ⟶ Fun(X, N(Fin∗))` over `p`. The library construction `fullSubcategory` keeps the
simplices all of whose vertices satisfy a condition.

The definition prints no claim. The claims below are added checks. The vertices of `Alg` are
exactly the ∞-operad maps, so both printed conditions are used. The condition is invariant under
equivalence in `Fun_{N(Fin∗)}(X, Y)`, and `Alg` is a quasicategory. The identity of an ∞-operad is
an ∞-operad map, and ∞-operad maps are closed under composition.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of `N(Fin∗)` given by
`f`. -/
def operadMap : Prop :=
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
  (∀ (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}), isInfinityOperad X p → isInfinityOperad Y q →
    let Fun : SSet.{u} := overMappingSpace (Over.mk p) (Over.mk q)
    let map (F : Fun _⦋0⦌) : X ⟶ Y := (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) F).left
    let P : ObjectProperty Fun.HomotopyCategory :=
      fun F ↦ isOperadMap p q (map (HomotopyCategory.objEquiv F))
    let Alg : Fun.Subcomplex := fullSubcategory Fun P
    (∀ F : X ⟶ Y, isOperadMap p q F ↔ ∃ A ∈ Alg.obj (op ⦋0⦌), map A = F) ∧
      P.IsClosedUnderIsomorphisms ∧ (Alg : SSet.{u}).Quasicategory) ∧
    (∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
      isInfinityOperad X p → isOperadMap p p (𝟙 X)) ∧
    ∀ (X Y Z : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u})
      (r : Z ⟶ FinitePointed.nerve.{u}), isInfinityOperad X p → isInfinityOperad Y q →
      isInfinityOperad Z r → ∀ (F : X ⟶ Y) (G : Y ⟶ Z), isOperadMap p q F → isOperadMap q r G →
        isOperadMap p r (F ≫ G)

end HASpec
