module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  fullSubcategory nerveEdge overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.8.2.8 (September 2017, p. 718), together with the unnumbered
characterization immediately following it.

Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category with underlying ∞-category `C`. A
commutative algebra object `A ∈ CAlg(C)` is *idempotent* if the multiplication map `A ⊗ A ⟶ A` is
an equivalence in `C`; equivalently, `map A` carries the active map `β ⟨2⟩ : ⟨2⟩ ⟶ ⟨1⟩` to a
`p`-coCartesian edge of `X`. `CAlg^idem(C)` is the full subcategory of `CAlg(C)` spanned by the
idempotent commutative algebra objects.

The statement verifies:
1. `CAlg^idem(C)` is a quasicategory and its defining predicate is closed under isomorphisms in
   `h(CAlg(C))`.
2. For any `A ∈ CAlg(C)`, unit `1 ∈ C`, binary tensor product `T : C ⊗ C ⟶ C`, unit map
   `e : 1 ⟶ A₁`, and multiplication map `m : A₁ ⊗ A₁ ⟶ A₁` induced by `A`:
   - `m` is an equivalence in `C` if and only if `map A` carries `β ⟨2⟩` to a `p`-coCartesian edge;
   - the composite `A₁ ⊗ 1 ⟶^{id ⊗ e} A₁ ⊗ A₁ ⟶^m A₁` is an equivalence in `C` (so up to the right
     unitor `A₁ ≃ A₁ ⊗ 1`, `id ⊗ e` is a right inverse to `m`);
   - `A` is an idempotent commutative algebra object if and only if `e` exhibits `A₁` as an
     idempotent object of `C`. -/
def idempotentCommutativeAlgebra : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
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
    let oneC : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let twoC : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let threeC : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    oneC ∧ twoC ∧ threeC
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
  let CAlg {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
      (Fun (𝟙 FinitePointed.nerve.{u}) p).Subcomplex :=
    fullSubcategory (Fun (𝟙 FinitePointed.nerve.{u}) p) fun F ↦
      isOperadMap (𝟙 FinitePointed.nerve.{u}) p (map (HomotopyCategory.objEquiv F))
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let induced {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) {M N : FinitePointed.{u}}
      (f : M ⟶ N) (F : fiber p (ComposableArrows.mk₀ M) ⟶ fiber p (ComposableArrows.mk₀ N)) :
      Prop :=
    ∃ H : fiber p (ComposableArrows.mk₀ M) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p _ ∧ ι₁ ≫ H = F ≫ inc p _ ∧
      H ≫ p = snd _ _ ≫ nerveEdge f ∧
      ∀ c : (fiber p (ComposableArrows.mk₀ M)) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isUnit {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (u : (fiber p one) _⦋0⦌) : Prop :=
    ∃ (x₀ : (fiber p (ComposableArrows.mk₀ (FinitePointed.obj 0))) _⦋0⦌)
      (d : Edge ((inc p _).app (op ⦋0⦌) x₀) ((inc p one).app (op ⦋0⦌) u)),
      p.app (op ⦋1⦌) d.edge = ComposableArrows.mk₁ (β (FinitePointed.obj 0)) ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge)
  let isTensor2 {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (T : fiber p one ⊗ fiber p one ⟶ fiber p one) : Prop :=
    ∃ (F₀ F₁ H : fiber p (ComposableArrows.mk₀ (FinitePointed.obj 2)) ⟶ fiber p one),
      induced p (ρ (FinitePointed.obj 2) ⟨0⟩) F₀ ∧
      induced p (ρ (FinitePointed.obj 2) ⟨1⟩) F₁ ∧
      induced p (β (FinitePointed.obj 2)) H ∧
      AreHomotopic (lift F₀ F₁ ≫ T) H
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    isOperadCocartesianFibration (𝟙 FinitePointed.nerve.{u}) p →
    let C : SSet.{u} := fiber p one
    let isIdemProp : ObjectProperty (CAlg p : SSet.{u}).HomotopyCategory := fun A ↦
      IsCocartesianEdge p (nerveEdge (β (FinitePointed.obj 2)) ≫
        map (HomotopyCategory.objEquiv A).1)
    let CAlgIdem : (CAlg p : SSet.{u}).Subcomplex := fullSubcategory (CAlg p : SSet.{u}) isIdemProp
    isIdemProp.IsClosedUnderIsomorphisms ∧
    (CAlgIdem : SSet.{u}).Quasicategory ∧
    ∀ (A : (CAlg p : SSet.{u}) _⦋0⦌) (unit A₁ : C _⦋0⦌) (T : C ⊗ C ⟶ C),
      (inc p one).app (op ⦋0⦌) A₁ = (map A.1).app (op ⦋0⦌) one →
      isUnit p unit → isTensor2 p T →
      let A₀ : X _⦋0⦌ := (map A.1).app (op ⦋0⦌) (ComposableArrows.mk₀ (FinitePointed.obj 0))
      let A₂ : X _⦋0⦌ := (map A.1).app (op ⦋0⦌) (ComposableArrows.mk₀ (FinitePointed.obj 2))
      let lA₁ : C ⟶ C := lift (SSet.const A₁) (𝟙 C) ≫ T
      ∀ (e : Edge unit A₁) (m : Edge (lA₁.app (op ⦋0⦌) A₁) A₁),
        -- `e` is the unit map of `A` in `C`
        (∃ (c₀ : Edge A₀ ((inc p one).app (op ⦋0⦌) unit))
          (u₀ : Edge A₀ ((inc p one).app (op ⦋0⦌) A₁)),
          IsCocartesianEdge p (SSet.yonedaEquiv.symm c₀.edge) ∧
          p.app (op ⦋1⦌) c₀.edge = ComposableArrows.mk₁ (β (FinitePointed.obj 0)) ∧
          SSet.yonedaEquiv.symm u₀.edge = nerveEdge (β (FinitePointed.obj 0)) ≫ map A.1 ∧
          Nonempty (Edge.CompStruct c₀ (e.map (inc p one)) u₀)) →
        -- `m` is the multiplication map of `A` in `C`
        (∃ (c₂ : Edge A₂ ((inc p one).app (op ⦋0⦌) (lA₁.app (op ⦋0⦌) A₁)))
          (μ₂ : Edge A₂ ((inc p one).app (op ⦋0⦌) A₁)),
          IsCocartesianEdge p (SSet.yonedaEquiv.symm c₂.edge) ∧
          p.app (op ⦋1⦌) c₂.edge = ComposableArrows.mk₁ (β (FinitePointed.obj 2)) ∧
          SSet.yonedaEquiv.symm μ₂.edge = nerveEdge (β (FinitePointed.obj 2)) ≫ map A.1 ∧
          Nonempty (Edge.CompStruct c₂ (m.map (inc p one)) μ₂)) →
        let eMap : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge
        let idTensorE : Edge (lA₁.app (op ⦋0⦌) unit) (lA₁.app (op ⦋0⦌) A₁) :=
          e.map lA₁
        (IsEquivalenceEdge (SSet.yonedaEquiv.symm m.edge) ↔
          isIdemProp (HomotopyCategory.mk A)) ∧
        IsIso (HomotopyCategory.homMk idTensorE ≫ HomotopyCategory.homMk m) ∧
        (isIdemProp (HomotopyCategory.mk A) ↔
          IsEquivalenceEdge (lift (SSet.const A₁) eMap ≫ T) ∧
          IsEquivalenceEdge (lift eMap (SSet.const A₁) ≫ T))

end HASpec
