module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge fullSubcategory nerveEdge overMappingSpace
  overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial


universe u

namespace HASpec

/-- Higher Algebra, Definition 2.1.3.1. Let `r : O ⟶ N(Fin∗)` be an ∞-operad, let `p : X ⟶ O` be a
fibration of ∞-operads and let `α : P ⟶ O` be a map of ∞-operads. The ∞-category `Alg_{P/O}(X)` is
the full subcategory of `Fun_O(P, X)` on the ∞-operad maps `P ⟶ X`. This is `AlgOver r α p` below.
The structure maps of `P` and `X` are `α ≫ r` and `p ≫ r`. `Alg s q` is the ∞-category of
∞-operad maps of Definition 2.1.2.7.

The definition prints three claims, and all are stated.
* Composition with `p` gives a map `π : Alg_P(X) ⟶ Alg_P(O)`, and `π` is a categorical fibration.
* `Alg_{P/O}(X)` is the fiber of `π` over the vertex `α`.
* For `P = O = N(Fin∗)` the map `α` is the identity, and the ∞-categories `Alg_{P/O}(X)`,
  `Alg_{/O}(X)` and `Alg_O(X)` are equal.

The statement also says that `Alg_{P/O}(X)` is an ∞-category. The maps `π` and `j` are fixed by
their composites with the inclusions `i` and `iOver` into `Fun(P, X)` and `Fun(P, O)`. The fiber is
the strict pullback.

The names `Alg_{/O}(X)` for `α = 𝟙 O` and `CAlg(X)` for the common value in the third claim are
notation.

The simplicial set `Fun α p` of maps over `O` is the library object `overMappingSpace`, the strict
fiber of `Fun(P, X) ⟶ Fun(P, O)` over `α`. The library construction `fullSubcategory` keeps the
simplices all of whose vertices satisfy a condition.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of `N(Fin∗)` given by
`f`. -/
def relativeAlgebras : Prop :=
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
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let Alg {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      (Fun s q).Subcomplex :=
    fullSubcategory (Fun s q) fun F ↦ isOperadMap s q (map (HomotopyCategory.objEquiv F))
  let AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (Fun α p).Subcomplex :=
    fullSubcategory (Fun α p) fun F ↦
      isOperadMap (α ≫ r) (p ≫ r) (map (HomotopyCategory.objEquiv F))
  let i {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      (Alg s q : SSet.{u}) ⟶ (ihom P).obj X :=
    (Alg s q).ι ≫ pullback.fst _ _
  let iOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (AlgOver r α p : SSet.{u}) ⟶ (ihom P).obj X :=
    (AlgOver r α p).ι ≫ pullback.fst _ _
  (∀ (O P X : SSet.{u}) [O.Quasicategory] [P.Quasicategory] [X.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O), isInfinityOperad O r →
    isInfinityOperad P (α ≫ r) → isInfinityOperad X (p ≫ r) → isOperadMap (α ≫ r) r α →
    isOperadFibration (p ≫ r) r p →
      (AlgOver r α p : SSet.{u}).Quasicategory ∧
      ∃ π : (Alg (α ≫ r) (p ≫ r) : SSet.{u}) ⟶ (Alg (α ≫ r) r : SSet.{u}),
        π ≫ i (α ≫ r) r = i (α ≫ r) (p ≫ r) ≫ (ihom P).map p ∧ IsCategoricalFibration π ∧
        ∃ a : (Alg (α ≫ r) r : SSet.{u}) _⦋0⦌, map a.1 = α ∧
          ∃ j : (AlgOver r α p : SSet.{u}) ⟶ (Alg (α ≫ r) (p ≫ r) : SSet.{u}),
            j ≫ i (α ≫ r) (p ≫ r) = iOver r α p ∧
              IsPullback j (stdSimplex.isTerminalObj₀.from _) π (SSet.const a)) ∧
  ∀ (X : SSet.{u}) [X.Quasicategory] (q : X ⟶ FinitePointed.nerve.{u}), isInfinityOperad X q →
    ∀ α : FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u}, isOperadMap (𝟙 _) (𝟙 _) α →
      α = 𝟙 _ ∧ AlgOver (𝟙 _) (𝟙 _) q = Alg (𝟙 _) q

end HASpec
