module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial


universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.3.4. Let `r : O ⟶ N(Fin∗)` be an ∞-operad, let `p : X ⟶ O` be a
coCartesian fibration of ∞-operads and let `K` be a simplicial set. Let `D` be the fiber product of
`Fun(K, X)` and `O` over `Fun(K, O)`, where `O` maps to the constant diagrams, and let `d : D ⟶ O`
be the projection. There are four claims.
* `d` is a coCartesian fibration of ∞-operads. This includes that `D` is an ∞-category.
* The fiber of `d` over `T` is isomorphic to `Fun(K, X_T)`. The isomorphism is the canonical one,
  because it is compatible with the maps to `Fun(K, X)`. The source says this for objects `T` over
  `⟨1⟩`. It is stated for every vertex `T` of `O`, as needed for the next claim.
* The operations are computed pointwise. If `F : X_T ⟶ X_U` is a functor attached to an edge
  `g : T ⟶ U` of `O`, then `Fun(K, F)` is attached to `g` for `d`, under the isomorphisms of the
  second claim. The functor `⊗_f` of Remark 2.1.2.16 is built from functors of this kind, for `f`
  and for the inert edges from the source of `f` to its factors. The statement for `⊗_f` itself
  follows, because `Fun(K, -)` preserves products and equivalences of functors. It is not stated
  separately.
* `Alg_{/O}(D)` is isomorphic to `Fun(K, Alg_{/O}(X))`. The isomorphism is the canonical one. It is
  compatible with the exchange `swap` of the two variables in `Fun(O, Fun(K, X))`.

`Alg p` is `Alg_{/O}(X)`, the full subcategory of the sections of `p` on the ∞-operad maps, as in
Definition 2.1.3.1. `induced p g F` says that `F` is the end of a natural family of `p`-coCartesian
edges over `g`, as in 2.1.2.12.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of `N(Fin∗)` given by
`f`. The assumption that `X` is a quasicategory is automatic for a coCartesian fibration. -/
def diagramOperad : Prop :=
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
  let fiber {X O : SSet.{u}} (p : X ⟶ O) (T : O _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ O)
  let induced {X O : SSet.{u}} (p : X ⟶ O) {T U : O _⦋0⦌} (g : Edge T U)
      (F : fiber p T ⟶ fiber p U) : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let swap (A B Y : SSet.{u}) : (ihom A).obj ((ihom B).obj Y) ⟶ (ihom B).obj ((ihom A).obj Y) :=
    curry (curry ((α_ _ _ _).inv ≫ (β_ A B).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      B ◁ (ihom.ev A).app _ ≫ (ihom.ev B).app Y))
  ∀ (O X : SSet.{u}) [O.Quasicategory] [X.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u})
    (p : X ⟶ O), isInfinityOperad O r → isOperadCocartesianFibration r p → ∀ K : SSet.{u},
      let D : SSet.{u} := pullback ((ihom K).map p) (curry (snd K O))
      let d : D ⟶ O := pullback.snd _ _
      let Alg {Y : SSet.{u}} (q : Y ⟶ O) : (Fun (𝟙 O) q).Subcomplex :=
        fullSubcategory (Fun (𝟙 O) q) fun F ↦
          isOperadMap r (q ≫ r) (map (HomotopyCategory.objEquiv F))
      let i {Y : SSet.{u}} (q : Y ⟶ O) : (Alg q : SSet.{u}) ⟶ (ihom O).obj Y :=
        (Alg q).ι ≫ pullback.fst _ _
      (∃ _ : D.Quasicategory, isOperadCocartesianFibration r d) ∧
      (∃ e : ∀ T : O _⦋0⦌, fiber d T ≅ (ihom K).obj (fiber p T),
        (∀ T, (e T).hom ≫ (ihom K).map (pullback.fst _ _) = pullback.fst _ _ ≫ pullback.fst _ _) ∧
        ∀ (T U : O _⦋0⦌) (g : Edge T U) (F : fiber p T ⟶ fiber p U), induced p g F →
          induced d g ((e T).hom ≫ (ihom K).map F ≫ (e U).inv)) ∧
      ∃ e : (Alg d : SSet.{u}) ≅ (ihom K).obj (Alg p : SSet.{u}),
        e.hom ≫ (ihom K).map (i p) = i d ≫ (ihom O).map (pullback.fst _ _) ≫ swap O K X

end HASpec
