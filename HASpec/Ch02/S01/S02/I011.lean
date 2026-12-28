module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge simplicialLeftCone simplicialLeftConeFunctor
  simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinStdIso)
open scoped Simplicial
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.2.11. Let `p : X ⟶ Y` be a fibration of ∞-operads, with structure
maps `r : X ⟶ N(Fin∗)` and `s : Y ⟶ N(Fin∗)`. Let `f i : x ⟶ xᵢ`, for `1 ≤ i ≤ m`, be inert edges of
`X` over maps `⟨n⟩ ⟶ ⟨nᵢ⟩` that split the ordinary elements of `⟨n⟩` into those of the `⟨nᵢ⟩`. Then
the edges form a `p`-limit diagram with cone point `x`. Inert means inert for `r`, and the limit is
relative to `p`.

The hypothesis on the maps `g i : ⟨n⟩ ⟶ ⟨nᵢ⟩` says that the induced map `α` is bijective. It sends
an ordinary element `j` of `⟨nᵢ⟩` to its only preimage under `g i`. The object `x` is required to
lie over `⟨n⟩`. This matters only for `m = 0`, where there are no edges to say it. Then `n = 0`.

The index set `⟨m⟩°` is the nerve `I` of the discrete category on `m` objects. A cone is a map from
the left cone `Δ[0] ⋆ I`, and `leg i` is its edge from the cone point to the vertex `i`. The source
says that the edges determine a diagram. This is read as follows. There is exactly one cone with
cone point `x` and legs `f i`, and every such cone is a `p`-limit diagram. The library notion
`IsRelativeLimitDiagram p` is the dual of HTT Definition 4.3.1.1. It asks that the opposite right
cone is a relative colimit diagram for the opposite of `p`.

A fibration of ∞-operads is an ∞-operad map that is a categorical fibration, as in Definitions
2.1.2.7 and 2.1.2.10. The three conditions of an ∞-operad are written out as in Definition 2.1.1.10.
Condition (2) is asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are
written out as in Definition 2.1.2.3. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of
`N(Fin∗)` given by `f`. -/
def operadFibrationInertLimit : Prop :=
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
  ∀ (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] (r : X ⟶ FinitePointed.nerve.{u})
    (s : Y ⟶ FinitePointed.nerve.{u}), isInfinityOperad X r → isInfinityOperad Y s →
    ∀ p : X ⟶ Y, isOperadFibration r s p →
      ∀ (N : FinitePointed.{u}) (m : ℕ) (K : ULift.{u} (Fin m) → FinitePointed.{u})
        (g : ∀ i, N ⟶ K i) (x : X _⦋0⦌) (f : ULift.{u} (Fin m) → ((Δ[1] : SSet.{u}) ⟶ X)),
        r.app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
        (∀ i, stdSimplex.δ 1 ≫ f i = SSet.const x ∧ f i ≫ r = nerveEdge (g i) ∧
          inertEdge r (f i)) →
        (∃ α : (Σ i, ULift.{u} (Fin (K i).arity)) → ULift.{u} (Fin N.arity),
          (∀ i j, (g i).toFun (some (α ⟨i, j⟩)) = some j) ∧ Function.Bijective α) →
        let I : SSet.{u} := nerve (Discrete (ULift.{u} (Fin m)))
        let leg (i : ULift.{u} (Fin m)) : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone I :=
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialLeftConeFunctor.map (SSet.const (ComposableArrows.mk₀ (Discrete.mk i)))
        let isCone (c : simplicialLeftCone I ⟶ X) : Prop :=
          simplicialLeftConePoint.app I ≫ c = SSet.const x ∧ ∀ i, leg i ≫ c = f i
        (∃! c, isCone c) ∧ ∀ c, isCone c → IsRelativeLimitDiagram p c

end HASpec
