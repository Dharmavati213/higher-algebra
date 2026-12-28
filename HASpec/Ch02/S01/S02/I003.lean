module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge nerveEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.1.2.3. Let `p : X ⟶ N(Fin∗)` be an ∞-operad. An edge of `X` is
inert when its image is an inert map and it is `p`-coCartesian. It is active when its image is an
active map. These conditions are `inertEdge` and `activeEdge` below. No library notion is available
for comparison.

The first claim makes the definition meaningful. Every edge of `X` lies over exactly one map of
finite pointed sets, so `p(f)` can be read as a map. The other claims are not printed in the
definition. They are added checks. An edge is an equivalence if and only if it is both inert and
active. In a triangle of `X` with `δ 2` first, `δ 0` second and `δ 1` as composite, the composite
of two inert edges is inert, and the composite of two active edges is active. These claims use only
condition (1) of an ∞-operad, but the hypothesis is kept as printed.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. An inert map has exactly one preimage
for each ordinary element (Definition 2.1.1.8). An active map sends only the basepoint `none` to
the basepoint (Definition 2.1.2.1). Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of
`N(Fin∗)` given by `f`. -/
def activeInertMorphisms : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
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
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}), isInfinityOperad X p →
    let inertEdge (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
      (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
        IsCocartesianEdge p e
    let activeEdge (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
      ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
    (∀ e : (Δ[1] : SSet.{u}) ⟶ X, ∃! f : Arrow FinitePointed.{u}, e ≫ p = nerveEdge f.hom) ∧
      (∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsEquivalenceEdge e ↔ inertEdge e ∧ activeEdge e) ∧
      (∀ σ : (Δ[2] : SSet.{u}) ⟶ X, inertEdge (stdSimplex.δ 2 ≫ σ) →
        inertEdge (stdSimplex.δ 0 ≫ σ) → inertEdge (stdSimplex.δ 1 ≫ σ)) ∧
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, activeEdge (stdSimplex.δ 2 ≫ σ) →
        activeEdge (stdSimplex.δ 0 ≫ σ) → activeEdge (stdSimplex.δ 1 ≫ σ)

end HASpec
