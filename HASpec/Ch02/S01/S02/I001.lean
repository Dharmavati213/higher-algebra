module

public import HigherAlgebra.FinitePointed.Defs

@[expose] public section

open CategoryTheory HigherAlgebra

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.1.2.1. A map `f : ⟨m⟩ ⟶ ⟨n⟩` of finite pointed sets is active when
the preimage of the basepoint is exactly the basepoint. Here `none` is the basepoint and `some i`
is an ordinary element.

The source gives only this condition. The first two clauses compare it with total functions on
ordinary elements. The map `f` is active if and only if it is given on ordinary elements by a
function `a` with ordinary values. Every such function comes from exactly one map of pointed sets.
So active maps `⟨m⟩ ⟶ ⟨n⟩` are the same as functions from `m` elements to `n` elements. For
`m = 0` there is one such map, and for `m > 0` and `n = 0` there is none.

The last two clauses are added checks. Isomorphisms are active, and active maps compose. -/
def activeMorphism : Prop :=
  let active {X Y : FinitePointed.{u}} (f : X ⟶ Y) : Prop := f.toFun ⁻¹' {none} = {none}
  (∀ (X Y : FinitePointed.{u}) (f : X ⟶ Y),
    active f ↔ ∃ a : ULift.{u} (Fin X.arity) → ULift.{u} (Fin Y.arity),
      ∀ i, f.toFun (some i) = some (a i)) ∧
    (∀ (X Y : FinitePointed.{u}) (a : ULift.{u} (Fin X.arity) → ULift.{u} (Fin Y.arity)),
      ∃! f : X ⟶ Y, ∀ i, f.toFun (some i) = some (a i)) ∧
    (∀ (X Y : FinitePointed.{u}) (e : X ≅ Y), active e.hom) ∧
    ∀ (X Y Z : FinitePointed.{u}) (f : X ⟶ Y) (g : Y ⟶ Z), active f → active g → active (f ≫ g)

end HASpec
