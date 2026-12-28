module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge SimplicialMap.IsEssentiallySurjective
  SimplicialMap.IsFullyFaithful)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.1.14. Let `p : X ⟶ N(Fin∗)` be a functor of ∞-categories that
satisfies (1) and (2) of 2.1.1.10. Then (3) is equivalent to (3′), which says that for each `n` the
functors `ρⁱ_!` from the fiber over `⟨n⟩` to the fiber over `⟨1⟩` form an equivalence onto the
`n`-fold power of the fiber over `⟨1⟩`.

The conditions are written out as in 2.1.1.10. Condition (2) is asked for every choice of
coCartesian lifts of the maps `ρⁱ`. A functor `F` of fibers is a choice of `f_!` when it is the end
of a natural family of coCartesian edges over `f`. This is `induced f F`. Condition (1) provides
such functors for inert `f`, but `F` is determined only up to equivalence. `threePrimeForAll` asks
(3′) for every choice of the functors `ρⁱ_!`, and `threePrimeForSome` for one choice in each degree.
The first two clauses say that both readings are equivalent to (3), so the choice does not matter.
The last two clauses are the explanation in the source. The comparison `φ` is fully faithful by (2),
and it is essentially surjective when (3) also holds.

The fibers are strict pullbacks, and `φ` is the map to the product of simplicial sets indexed by the
ordinary elements of `⟨n⟩`. For `n = 0` the product is a point. Equivalences are the categorical
equivalences of simplicial sets. -/
def operadFiberProducts : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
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
    let fiber (M : FinitePointed.{u}) : SSet.{u} :=
      pullback p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
    let induced {M N : FinitePointed.{u}} (f : M ⟶ N) (F : fiber M ⟶ fiber N) : Prop :=
      ∃ H : fiber M ⊗ Δ[1] ⟶ X,
        ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
        H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
        ∀ c : (fiber M) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
    let φ (N : FinitePointed.{u})
        (F : ULift.{u} (Fin N.arity) → (fiber N ⟶ fiber (FinitePointed.obj 1))) :
        fiber N ⟶ ∏ᶜ fun _ : ULift.{u} (Fin N.arity) ↦ fiber (FinitePointed.obj 1) := Pi.lift F
    let threePrimeForAll : Prop := ∀ (N : FinitePointed.{u})
      (F : ULift.{u} (Fin N.arity) → (fiber N ⟶ fiber (FinitePointed.obj 1))),
      (∀ i, induced (ρ N i) (F i)) → categoricalEquivalences (φ N F)
    let threePrimeForSome : Prop := ∀ N : FinitePointed.{u},
      ∃ F : ULift.{u} (Fin N.arity) → (fiber N ⟶ fiber (FinitePointed.obj 1)),
        (∀ i, induced (ρ N i) (F i)) ∧ categoricalEquivalences (φ N F)
    one → twoForAll →
      (three ↔ threePrimeForAll) ∧ (three ↔ threePrimeForSome) ∧
      (∀ (N : FinitePointed.{u})
        (F : ULift.{u} (Fin N.arity) → (fiber N ⟶ fiber (FinitePointed.obj 1))),
        (∀ i, induced (ρ N i) (F i)) → SimplicialMap.IsFullyFaithful (φ N F)) ∧
      (three → ∀ (N : FinitePointed.{u})
        (F : ULift.{u} (Fin N.arity) → (fiber N ⟶ fiber (FinitePointed.obj 1))),
        (∀ i, induced (ρ N i) (F i)) → SimplicialMap.IsEssentiallySurjective (φ N F))

end HASpec
