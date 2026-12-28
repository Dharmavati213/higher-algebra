module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.2.20. Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category and
let `C` be its fiber over `⟨1⟩`. This is the underlying ∞-category. There are two claims.
* The active maps `⟨0⟩ ⟶ ⟨1⟩` and `⟨2⟩ ⟶ ⟨1⟩` determine functors `Δ[0] ⟶ C` and `C ⊗ C ⟶ C`, up to
  a contractible space of choices. Here `C ⊗ C` is the product of simplicial sets.
* For all choices `e` and `T` of these functors, the homotopy category of `C` has a symmetric
  monoidal structure. Its unit is the object `e`, and its tensor product is the functor induced
  by `T`.

A symmetric monoidal ∞-category is meant in the sense of Definition 2.0.0.7. This is a coCartesian
fibration with condition (∗), which is `starForAll`. By Example 2.1.2.18 it is the same as a
coCartesian fibration of ∞-operads over `N(Fin∗)`.

`transport f H` says that `H` is a natural family of `p`-coCartesian edges over `f`. Let `x` be a
family of `n` functors `A ⟶ C`. A `choice` consists of a functor from `A` to the fiber over `⟨n⟩`,
families of coCartesian edges from it to the `xᵢ` over the maps `ρⁱ`, and one more such family `H`
over the active map `β : ⟨n⟩ ⟶ ⟨1⟩`. Its value is the end of `H`. This is the functor of
Remark 2.1.2.16 for `β`, applied to `x`. The unit is the case `n = 0`, and the tensor product is the
case `n = 2` with the two projections of `C ⊗ C`.

The first claim says that a choice on `A` extends along every monomorphism `A ⟶ B`. For empty `A`
this gives the existence of a choice. For the boundary inclusions of `B ⊗ Δ[k]` it says that the
simplicial set of choices for `x` is a contractible Kan complex. It is stated for every `n`.

The source says that the axioms hold up to homotopy and does not print them. Our reading is that
Mathlib's axioms of a symmetric monoidal category hold in the homotopy category. The source does not
describe the associativity, unit and commutativity isomorphisms, and the statement only says that
they exist. Coherence above the homotopy category is not part of the statement. -/
def symmetricMonoidalOperations : Prop :=
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    let fiber (M : FinitePointed.{u}) : SSet.{u} :=
      pullback p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
    let transport {A : SSet.{u}} {M N : FinitePointed.{u}} (f : M ⟶ N) (H : A ⊗ Δ[1] ⟶ X) : Prop :=
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
        ∀ a : A _⦋0⦌, IsCocartesianEdge p (lift (SSet.const a) (𝟙 _) ≫ H)
    let induced {M N : FinitePointed.{u}} (f : M ⟶ N) (F : fiber M ⟶ fiber N) : Prop :=
      ∃ H : fiber M ⊗ Δ[1] ⟶ X,
        ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧ transport f H
    let starForAll : Prop := ∀ (N : FinitePointed.{u})
      (F : ULift.{u} (Fin N.arity) → (fiber N ⟶ fiber (FinitePointed.obj 1))),
        (∀ i, induced (ρ N i) (F i)) → categoricalEquivalences (Pi.lift F)
    IsCocartesianFibration p ∧ starForAll →
      let C : SSet.{u} := fiber (FinitePointed.obj 1)
      let choice (N : FinitePointed.{u}) {A : SSet.{u}} (x : ULift.{u} (Fin N.arity) → (A ⟶ C))
          (K : ULift.{u} (Fin N.arity) → (A ⊗ Δ[1] ⟶ X)) (H : A ⊗ Δ[1] ⟶ X) : Prop :=
        (∀ i, transport (ρ N i) (K i) ∧ ι₀ ≫ K i = ι₀ ≫ H ∧ ι₁ ≫ K i = x i ≫ pullback.fst _ _) ∧
          transport (β N) H
      let isProduct (N : FinitePointed.{u}) {A : SSet.{u}} (x : ULift.{u} (Fin N.arity) → (A ⟶ C))
          (G : A ⟶ C) : Prop :=
        ∃ K H, choice N x K H ∧ ι₁ ≫ H = G ≫ pullback.fst _ _
      (∀ (N : FinitePointed.{u}) (A B : SSet.{u}) (j : A ⟶ B) [Mono j]
        (x : ULift.{u} (Fin N.arity) → (B ⟶ C)) (K : ULift.{u} (Fin N.arity) → (A ⊗ Δ[1] ⟶ X))
        (H : A ⊗ Δ[1] ⟶ X), choice N (fun i ↦ j ≫ x i) K H →
          ∃ K' H', choice N x K' H' ∧ (∀ i, j ▷ Δ[1] ≫ K' i = K i) ∧ j ▷ Δ[1] ≫ H' = H) ∧
      ∀ (e : (Δ[0] : SSet.{u}) ⟶ C) (T : C ⊗ C ⟶ C),
        isProduct (FinitePointed.obj 0) (fun i ↦ i.down.elim0) e →
        isProduct (FinitePointed.obj 2) (fun i ↦ ![fst C C, snd C C] i.down) T →
          ∃ (_ : MonoidalCategory C.HomotopyCategory) (_ : SymmetricCategory C.HomotopyCategory),
            𝟙_ C.HomotopyCategory = HomotopyCategory.mk (SSet.yonedaEquiv e) ∧
            tensor C.HomotopyCategory =
              Truncated.HomotopyCategory.BinaryProduct.inverse _ _ ⋙ mapHomotopyCategory T

end HASpec
