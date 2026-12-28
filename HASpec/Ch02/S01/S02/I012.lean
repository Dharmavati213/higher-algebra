module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.1.2.12. Let `r : O ⟶ N(Fin∗)` be an ∞-operad and `p : X ⟶ O` a
coCartesian fibration. Then the following are equivalent.
* (a) The composite `X ⟶ O ⟶ N(Fin∗)` is an ∞-operad.
* (b) For every object `T` of `O` over `⟨n⟩` that decomposes as `T₁ ⊕ ⋯ ⊕ Tₙ`, the functors from the
  fiber `X_T` to the fibers `X_{Tᵢ}` form an equivalence from `X_T` to the product of the `X_{Tᵢ}`.

A decomposition of `T` is a family of inert edges `gᵢ : T ⟶ Tᵢ` over the maps `ρⁱ`. A functor `F` of
fibers is a choice of the functor attached to an edge `g` of `O` when it is the end of a natural
family of `p`-coCartesian edges over `g`. This is `induced g F`. Such functors exist because `p` is
a coCartesian fibration, but `F` is determined only up to equivalence. `bForAll` asks (b) for every
decomposition of `T` and every choice of the functors. `bForSome` asks it for one decomposition of
each `T` and one choice of the functors. Both readings are equivalent to (a), so the choices do not
matter.

The fibers are strict pullbacks, and the comparison is the map to the product of simplicial sets
indexed by the ordinary elements of `⟨n⟩`. For `n = 0` the product is a point. Equivalences are the
categorical equivalences of simplicial sets. The three conditions of an ∞-operad are written out as
in Definition 2.1.1.10. Condition (2) is asked for every choice of coCartesian lifts of the maps
`ρⁱ`. The assumption that `X` is a quasicategory is automatic, because `p` is an inner fibration. -/
def operadCocartesianCriterion : Prop :=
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
  ∀ (O : SSet.{u}) [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}), isInfinityOperad O r →
    ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ O), IsCocartesianFibration p →
      let inertOver {T T' : O _⦋0⦌} (g : Edge T T') {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
        r.app (op ⦋1⦌) g.edge = ComposableArrows.mk₁ f ∧ inert f ∧
          IsCocartesianEdge r (SSet.yonedaEquiv.symm g.edge)
      let fiber (T : O _⦋0⦌) : SSet.{u} := pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ O)
      let induced {T T' : O _⦋0⦌} (g : Edge T T') (F : fiber T ⟶ fiber T') : Prop :=
        ∃ H : fiber T ⊗ Δ[1] ⟶ X,
          ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
          H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
          ∀ c : (fiber T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
      let bForAll : Prop := ∀ (N : FinitePointed.{u}) (T : O _⦋0⦌),
        r.app (op ⦋0⦌) T = ComposableArrows.mk₀ N →
        ∀ (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (g : ∀ i, Edge T (T' i)),
          (∀ i, inertOver (g i) (ρ N i)) → ∀ F : ∀ i, fiber T ⟶ fiber (T' i),
            (∀ i, induced (g i) (F i)) → categoricalEquivalences (Pi.lift F)
      let bForSome : Prop := ∀ (N : FinitePointed.{u}) (T : O _⦋0⦌),
        r.app (op ⦋0⦌) T = ComposableArrows.mk₀ N →
        ∃ (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (g : ∀ i, Edge T (T' i))
          (F : ∀ i, fiber T ⟶ fiber (T' i)),
          (∀ i, inertOver (g i) (ρ N i)) ∧ (∀ i, induced (g i) (F i)) ∧
            categoricalEquivalences (Pi.lift F)
      (isInfinityOperad X (p ≫ r) ↔ bForAll) ∧ (isInfinityOperad X (p ≫ r) ↔ bForSome)

end HASpec
