module

public import HigherAlgebra.FinitePointed.Defs

@[expose] public section

open CategoryTheory HigherAlgebra

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.1.1.8. A map `f : ⟨m⟩ ⟶ ⟨n⟩` of finite pointed sets is inert when
every ordinary element `i` of `⟨n⟩` has exactly one preimage. Here `some i` is an ordinary element
and `none` is the basepoint. The preimage is taken in all of `⟨m⟩`.

The source gives only this condition. The first clause compares it with an independent
description: up to an isomorphism of the source, `f` is the standard projection `⟨n + k⟩ ⟶ ⟨n⟩`
for some `k`. That projection keeps the first `n` ordinary elements and sends the last `k` to the
basepoint.

The other three clauses are added checks, which later items use. Isomorphisms are inert, inert
maps compose, and the maps `ρⁱ : ⟨n⟩ ⟶ ⟨1⟩` of Notation 2.0.0.2 are inert. The map `ρⁱ` sends `i`
to the ordinary element of `⟨1⟩` and everything else to the basepoint. -/
def inertMorphism : Prop :=
  let inert {X Y : FinitePointed.{u}} (f : X ⟶ Y) : Prop :=
    ∀ i : ULift.{u} (Fin Y.arity), ∃! x : Option (ULift.{u} (Fin X.arity)), f.toFun x = some i
  (∀ (X Y : FinitePointed.{u}) (f : X ⟶ Y),
    inert f ↔ ∃ (k : ℕ) (e : FinitePointed.obj (Y.arity + k) ≅ X),
      ∀ j : ULift.{u} (Fin (Y.arity + k)), (e.hom ≫ f).toFun (some j) =
        if h : j.down.val < Y.arity then some ⟨⟨j.down.val, h⟩⟩ else none) ∧
    (∀ (X Y : FinitePointed.{u}) (e : X ≅ Y), inert e.hom) ∧
    (∀ (X Y Z : FinitePointed.{u}) (f : X ⟶ Y) (g : Y ⟶ Z), inert f → inert g → inert (f ≫ g)) ∧
    ∀ (n : ℕ) (i : ULift.{u} (Fin n)) (ρ : FinitePointed.obj.{u} n ⟶ FinitePointed.obj 1),
      (∀ j, ρ.toFun (some j) = if j = i then some ⟨0⟩ else none) → inert ρ

end HASpec
