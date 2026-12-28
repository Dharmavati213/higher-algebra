module

public import HigherAlgebra.FinitePointed.Defs

@[expose] public section

open CategoryTheory HigherAlgebra

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.1.9. Let `f : ⟨m⟩ ⟶ ⟨n⟩` be inert, so every ordinary element of
`⟨n⟩` has exactly one preimage. Then there is an injective map `α` from the ordinary elements of
`⟨n⟩` to those of `⟨m⟩` such that the fiber of `f` over each `i` is `{α i}`, and `α` is the only
map with these fibers.

The fiber is a subset of all of `⟨m⟩`, with basepoint `none`. The equation therefore also says
that the preimage of an ordinary element is never the basepoint. -/
def inertInjection : Prop :=
  ∀ (X Y : FinitePointed.{u}) (f : X ⟶ Y),
    (∀ i : ULift.{u} (Fin Y.arity),
      ∃! x : Option (ULift.{u} (Fin X.arity)), f.toFun x = some i) →
    ∃ α : ULift.{u} (Fin Y.arity) → ULift.{u} (Fin X.arity), Function.Injective α ∧
      ∀ β : ULift.{u} (Fin Y.arity) → ULift.{u} (Fin X.arity),
        (∀ i, f.toFun ⁻¹' {some i} = {some (β i)}) ↔ β = α

end HASpec
