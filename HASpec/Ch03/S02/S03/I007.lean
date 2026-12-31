module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Operad.MultimorphismSpace
public import HigherToposTheory.Chapter5.PresentableFibrations
public import HigherToposTheory.Chapter5.SiftedSimplicialSets

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherAlgebra.Limits (HasColimitsOfShape PreservesColimitsOfShape)
open HigherAlgebra.Operad (IsDirectSum IsInfinityOperad)
open HigherAlgebra.Quasicategory (EdgeOver)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsSifted)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 3.2.3.7 (p. 367). Suppose that `K` is sifted and `p : C ⟶ O` is a
coCartesian fibration of ∞-operads compatible with `K`-indexed colimits. For each edge
`f : X ⟶ Y` of `O`, the transport along `f` takes every colimit cone of shape `K` in the strict
fiber over `X` to a colimit cone in the strict fiber over `Y`.

Compatibility is as in Definition 3.1.1.18 and Lemma 3.2.3.4. Each unary fiber admits
`K`-indexed colimits. For each operation `f` over `allToOne N`, the tensor functor determined
by `f` and the inert projections of its source preserves `K`-indexed colimits separately in
each variable. The other coordinates are fixed at the vertices `x j` of their fibers.
An induced transport uses a cylinder over the given edge, with the two fiber endpoint maps
and a `p`-coCartesian edge at each vertex of the source fiber. -/
def siftedColimitPreservationOfOperadicTransports : Prop :=
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O),
    IsInfinityOperad r → IsCocartesianFibration p → IsInfinityOperad (p ≫ r) →
      let induced {T U : O _⦋0⦌} (f : Edge T U) (F : strictFiber p T ⟶ strictFiber p U) : Prop :=
        ∃ H : strictFiber p T ⊗ Δ[1] ⟶ C,
          ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
          H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge ∧
          ∀ c : (strictFiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
      let isTensor {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌}
          {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
          (G : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U) : Prop :=
        ∃ (F : ∀ i, strictFiber p T ⟶ strictFiber p (T' i)) (L : strictFiber p T ⟶ strictFiber p U),
          (∀ i, induced (g i) (F i)) ∧ induced f L ∧ AreHomotopic (Pi.lift F ≫ G) L
      let unarySlice {N : FinitePointed.{u}} (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌)
          (i : ULift.{u} (Fin N.arity)) (x : ∀ j, (strictFiber p (T' j)) _⦋0⦌) :
          strictFiber p (T' i) ⟶ ∏ᶜ fun j ↦ strictFiber p (T' j) :=
        Pi.lift fun j ↦
          if h : j = i then eqToHom (congrArg (fun k ↦ strictFiber p (T' k)) h.symm)
          else SSet.const (x j)
      let compatibleAt (K : SSet.{u}) : Prop :=
        (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
          HasColimitsOfShape K (strictFiber p X)) ∧
        ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
          (g : ∀ i, Edge T (T' i)) (f : Edge T U) (G : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U),
          IsDirectSum r T' T g → EdgeOver r f (FinitePointed.allToOne N) → isTensor g f G →
            ∀ (i : ULift.{u} (Fin N.arity)) (x : ∀ j, (strictFiber p (T' j)) _⦋0⦌),
              PreservesColimitsOfShape K (unarySlice T' i x ≫ G)
      ∀ (K : SSet.{u}), IsSifted K → compatibleAt K →
        ∀ (X Y : O _⦋0⦌) (f : Edge X Y) (F : strictFiber p X ⟶ strictFiber p Y),
          induced f F → PreservesColimitsOfShape K F

end HASpec
