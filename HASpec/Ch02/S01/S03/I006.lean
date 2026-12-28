module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv trivialKanFibrations)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial


universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.3.6. `Triv` is the nerve of the subcategory of `Fin∗` with all objects
and the inert maps, as in Example 2.1.1.20, and `incl` is its inclusion. Let `r : O ⟶ N(Fin∗)` be an
∞-operad. There are five claims.
* `incl` is a monomorphism, so `Triv` is a simplicial subset of `N(Fin∗)`.
* There is at most one map of ∞-operads from `O` to `Triv`.
* If there is one, then it is a coCartesian fibration of ∞-operads.
* The fiber product `T` of `O` and `Triv` over `N(Fin∗)` is an ∞-operad with a coCartesian fibration
  of ∞-operads to `Triv`, and `Alg_Triv(O)` is isomorphic to `Alg_{/Triv}(T)`. The isomorphism is
  compatible with the projection `T ⟶ O`.
* Evaluation at `⟨1⟩` is a trivial Kan fibration from `Alg_Triv(O)` to the fiber of `r` over `⟨1⟩`.

In the third claim the source only says coCartesian fibration. By Definition 2.1.2.13 this is a
coCartesian fibration of ∞-operads exactly when it is a coCartesian fibration of simplicial sets,
since `O` is an ∞-operad and the map lies over `N(Fin∗)`. So the two readings agree.

`Alg s q` is the ∞-category of ∞-operad maps of Definition 2.1.2.7, and `AlgOver r α p` is the
∞-category `Alg_{P/O}(X)` of Definition 2.1.3.1, here with `α` the identity of `Triv`. The map `E`
is fixed by the equation for it, in which `ev a Y` evaluates at the vertex `a`.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of `N(Fin∗)` given by
`f`. -/
def trivialOperadMaps : Prop :=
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
  let Alg {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      (Fun s q).Subcomplex :=
    fullSubcategory (Fun s q) fun F ↦ isOperadMap s q (map (HomotopyCategory.objEquiv F))
  let AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (Fun α p).Subcomplex :=
    fullSubcategory (Fun α p) fun F ↦
      isOperadMap (α ≫ r) (p ≫ r) (map (HomotopyCategory.objEquiv F))
  let fiber {X O : SSet.{u}} (p : X ⟶ O) (T : O _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ O)
  let ev {A : SSet.{u}} (a : A _⦋0⦌) (Y : SSet.{u}) : (ihom A).obj Y ⟶ Y :=
    lift (SSet.const a) (𝟙 _) ≫ (ihom.ev A).app Y
  let W : MorphismProperty FinitePointed.{u} := fun _ _ f ↦ inert f
  ∃ _ : W.IsMultiplicative,
    let incl : nerve (WideSubcategory W) ⟶ FinitePointed.nerve.{u} :=
      nerveMap (wideSubcategoryInclusion W)
    Mono incl ∧
    ∀ (O : SSet.{u}) [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}), isInfinityOperad O r →
      (∀ p p' : O ⟶ nerve (WideSubcategory W), isOperadMap r incl p → isOperadMap r incl p' →
        p = p') ∧
      (∀ p : O ⟶ nerve (WideSubcategory W), isOperadMap r incl p →
        isOperadCocartesianFibration incl p) ∧
      (let T : SSet.{u} := pullback r incl
        let t : T ⟶ nerve (WideSubcategory W) := pullback.snd r incl
        (∃ _ : T.Quasicategory, isOperadCocartesianFibration incl t) ∧
        ∃ e : (Alg incl r : SSet.{u}) ≅ (AlgOver incl (𝟙 _) t : SSet.{u}),
          e.hom ≫ (AlgOver incl (𝟙 _) t).ι ≫ pullback.fst _ _ ≫ (ihom _).map (pullback.fst r incl) =
            (Alg incl r).ι ≫ pullback.fst _ _) ∧
      ∃ E : (Alg incl r : SSet.{u}) ⟶ fiber r (ComposableArrows.mk₀ (FinitePointed.obj 1)),
        E ≫ pullback.fst _ _ = (Alg incl r).ι ≫ pullback.fst _ _ ≫
          ev (ComposableArrows.mk₀ ⟨FinitePointed.obj 1⟩) O ∧
        trivialKanFibrations E

end HASpec
