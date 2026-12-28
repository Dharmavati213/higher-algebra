module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.ComponentSubcomplex
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (snd)
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse componentSubcomplex
  leftJoinExtensions leftJoinExtensionsProjection rightMappingSpace rightMappingSpacePostcompose
  rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Notation 2.1.1.16. Let `p : X ⟶ N(Fin∗)` be an ∞-operad. Let `s` be a sum of the
sequence `z₁, …, zₙ` of objects over `⟨1⟩`, and let `y` be an object over `⟨1⟩`. The space
`Mul({zᵢ}, y)` is the union of the components of the mapping space from `s` to `y` that lie over the
map `β : ⟨n⟩ ⟶ ⟨1⟩`. It is `mul N s y` below.

The conditions of an ∞-operad are written out as in 2.1.1.10, and sums (`isSum`) as in 2.1.1.15. The
map `β` sends every ordinary element to the ordinary element. Mapping spaces are the right mapping
spaces, whose vertices are the edges `s ⟶ y`. A component lies over `β` when it contains an edge
over `β`. For `n = 0` the object `s` lies over `⟨0⟩` and `β` is the only map `⟨0⟩ ⟶ ⟨1⟩`.

The source makes these claims.
* `β` is the unique map such that only the basepoint goes to the basepoint.
* `mul N s y` is a space, that is, a Kan complex.
* It does not depend on the choice of the sum, up to a canonical isomorphism in the homotopy category
  of spaces. For two sums `s` and `s'` there is a homotopy equivalence `φ`. It is precomposition with
  an edge `g : s' ⟶ s` that is compatible with the edges to the `zᵢ`. Up to homotopy it is the only
  map of this kind, for all choices of `g` and of the precomposition. This is our reading of
  "canonical".

One claim is added. All edges in a component over `β` lie over `β`, so `mul N s y` consists of the
simplices with all vertices over `β`. This is the subcomplex `mapOver s y β` used in 2.1.1.10.

The library gives precomposition for right mapping spaces as a morphism in the homotopy category of
Kan complexes, by transport along an edge. Here a map of simplicial sets is needed, so transport is
written out. `precomposition g φ` says that `φ` is a transport along `g` in the projection from the
objects over `y` to `X`. The witness `H` is a homotopy over `g` from `φ` to the inclusion of
`mul N s y`. -/
def operadMultimorphismSpace : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  (∀ (N : FinitePointed.{u}) (f : N ⟶ FinitePointed.obj 1),
    f.toFun ⁻¹' {none} = {none} ↔ f = β N) ∧
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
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
    let twoForAll : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    let isSum {N : FinitePointed.{u}} (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (s : X _⦋0⦌)
        (e : ∀ i, Edge s (z i)) : Prop :=
      over s N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    let mul (N : FinitePointed.{u}) (s y : X _⦋0⦌) : (rightMappingSpace s y).Subcomplex :=
      componentSubcomplex fun c ↦
        ∃ a, π₀.mk a = c ∧ edgeOver (rightMappingSpaceVertexEquiv s y a) (β N)
    let toOver (s y : X _⦋0⦌) :
        rightMappingSpace s y ⟶ leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) :=
      pullback.fst _ _
    let precomposition {N : FinitePointed.{u}} {s s' y : X _⦋0⦌} (g : Edge s' s)
        (φ : (mul N s y : SSet.{u}) ⟶ (mul N s' y : SSet.{u})) : Prop :=
      ∃ H : (mul N s y : SSet.{u}) ⊗ Δ[1] ⟶ leftJoinExtensions (SSet.const y),
        ι₀ ≫ H = φ ≫ (mul N s' y).ι ≫ toOver s' y ∧ ι₁ ≫ H = (mul N s y).ι ≫ toOver s y ∧
        H ≫ leftJoinExtensionsProjection _ = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge
    one → twoForAll → three →
      (∀ (N : FinitePointed.{u}) (s y : X _⦋0⦌),
        (mul N s y : SSet.{u}).KanComplex ∧ mul N s y = mapOver s y (β N)) ∧
      ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (s s' y : X _⦋0⦌)
        (e : ∀ i, Edge s (z i)) (e' : ∀ i, Edge s' (z i)),
        isSum z s e → isSum z s' e' → over y (FinitePointed.obj 1) →
        let compatible (g : Edge s' s) : Prop :=
          ∀ i, Nonempty (Edge.CompStruct g (e i) (e' i))
        ∃ φ : (mul N s y : SSet.{u}) ⟶ (mul N s' y : SSet.{u}),
          HasSimplicialHomotopyInverse φ ∧ (∃ g, compatible g ∧ precomposition g φ) ∧
          ∀ g φ', compatible g → precomposition g φ' → Nonempty (SSet.Homotopy φ φ')

end HASpec
