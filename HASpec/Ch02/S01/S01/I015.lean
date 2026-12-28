module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.1.15. Let `p : X ⟶ N(Fin∗)` be an ∞-operad. Finite sequences
`z₁, …, zₙ` of objects over `⟨1⟩` correspond to objects over `⟨n⟩`. The object of a sequence is
written `z₁ ⊕ ⋯ ⊕ zₙ`.

The conditions of an ∞-operad are written out as in 2.1.1.10. The source obtains the correspondence
from the equivalence of 2.1.1.14. On objects, that equivalence is given by coCartesian edges over
the maps `ρⁱ`. So `isSum z s e` says that `s` lies over `⟨n⟩` and that `e i : s ⟶ z i` is a
coCartesian edge over `ρⁱ` for each `i`. The equivalence of ∞-categories itself is 2.1.1.14 and is
not repeated. For `n = 0` a sum is any object over `⟨0⟩`.

There are five claims.
* Every sequence has a sum.
* Two sums of a sequence are equivalent. The equivalence `g` lies over the identity, and it is
  compatible with the edges to the `zᵢ`. It is the only compatible edge up to homotopy. The source
  only says that the sum is well defined up to equivalence.
* Every object over `⟨n⟩` is the sum of a sequence.
* That sequence is unique up to equivalences over the identity that are compatible with the edges.
* For `x` over `⟨m⟩` and `y` over `⟨n⟩` there is an object `s` over `⟨m + n⟩` which is a sum of the
  sequence of `x` followed by the sequence of `y`. This is `x ⊕ y`. One object `s` serves for all
  choices of the two sequences. It is unique up to equivalence by the second claim.

The source leaves two points implicit: the compatibility with the edges in the fourth claim, and
that one object `s` serves for all choices in the fifth. -/
def operadObjectSequences : Prop :=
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
    let isSum {N : FinitePointed.{u}} (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (s : X _⦋0⦌)
        (e : ∀ i, Edge s (z i)) : Prop :=
      over s N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one → twoForAll → three →
      (∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
        (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ s e, isSum z s e) ∧
      (∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (s s' : X _⦋0⦌)
        (e : ∀ i, Edge s (z i)) (e' : ∀ i, Edge s' (z i)), isSum z s e → isSum z s' e' →
        ∃ g : Edge s s', Nonempty g.InvStruct ∧ edgeOver g (𝟙 N) ∧
          (∀ i, Nonempty (Edge.CompStruct g (e' i) (e i))) ∧
          ∀ g' : Edge s s', (∀ i, Nonempty (Edge.CompStruct g' (e' i) (e i))) →
            Nonempty (Edge.CompStruct g (Edge.id s') g')) ∧
      (∀ (N : FinitePointed.{u}) (s : X _⦋0⦌), over s N →
        ∃ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge s (z i)),
          (∀ i, over (z i) (FinitePointed.obj 1)) ∧ isSum z s e) ∧
      (∀ (N : FinitePointed.{u}) (s : X _⦋0⦌) (z z' : ULift.{u} (Fin N.arity) → X _⦋0⦌)
        (e : ∀ i, Edge s (z i)) (e' : ∀ i, Edge s (z' i)), isSum z s e → isSum z' s e' →
        ∀ i, ∃ k : Edge (z i) (z' i), Nonempty k.InvStruct ∧
          edgeOver k (𝟙 (FinitePointed.obj 1)) ∧ Nonempty (Edge.CompStruct (e i) k (e' i))) ∧
      (∀ (M N : FinitePointed.{u}) (x y : X _⦋0⦌), over x M → over y N → ∃ s : X _⦋0⦌,
        ∀ (z : ULift.{u} (Fin M.arity) → X _⦋0⦌) (w : ULift.{u} (Fin N.arity) → X _⦋0⦌)
          (a : ∀ i, Edge x (z i)) (b : ∀ j, Edge y (w j)), isSum z x a → isSum w y b →
          ∃ e, isSum (N := FinitePointed.obj (M.arity + N.arity))
            (fun k ↦ Fin.append (z ∘ ULift.up) (w ∘ ULift.up) k.down) s e)

end HASpec
