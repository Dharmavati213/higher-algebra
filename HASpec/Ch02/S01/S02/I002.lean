module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.ReedyCategory
public import Mathlib.CategoryTheory.MorphismProperty.Retract

@[expose] public section

open CategoryTheory HigherAlgebra

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.2.2. A map of finite pointed sets is inert when every ordinary
element of the target has exactly one preimage (Definition 2.1.1.8). It is active when only the
basepoint goes to the basepoint (Definition 2.1.2.1). Both conditions are written out here, with
`none` as the basepoint.

The first clause says that every map `f` is an inert map followed by an active map. The second
clause compares two such factorizations of the same map. There is exactly one isomorphism between
the middle objects that is compatible with both maps. In Lean `i ≫ a` means first `i`, then `a`.

The other clauses say that inert and active maps form a factorization system on the ordinary
category `Fin∗`, with the inert maps on the left. HTT, Definition 5.2.8.8, asks for three things.
Both classes are stable under retracts, every map factors, and left maps are orthogonal to right
maps. In an ordinary category orthogonal means that each commutative square has exactly one
diagonal filler. The library notion `IsOrthogonalFactorizationSystem` contains the factorizations
and the unique fillers. It also says that each class consists of all maps orthogonal to the other.
Stability under retracts is stated separately. -/
def inertActiveFactorization : Prop :=
  let inert : MorphismProperty FinitePointed.{u} := fun X Y f ↦
    ∀ i : ULift.{u} (Fin Y.arity), ∃! x : Option (ULift.{u} (Fin X.arity)), f.toFun x = some i
  let active : MorphismProperty FinitePointed.{u} := fun _ _ f ↦ f.toFun ⁻¹' {none} = {none}
  (∀ (X Z : FinitePointed.{u}) (f : X ⟶ Z),
    ∃ (Y : FinitePointed.{u}) (i : X ⟶ Y) (a : Y ⟶ Z), inert i ∧ active a ∧ i ≫ a = f) ∧
    (∀ (X Y Y' Z : FinitePointed.{u}) (i : X ⟶ Y) (a : Y ⟶ Z) (i' : X ⟶ Y') (a' : Y' ⟶ Z),
      inert i → active a → inert i' → active a' → i ≫ a = i' ≫ a' →
        ∃! e : Y ≅ Y', i ≫ e.hom = i' ∧ e.hom ≫ a' = a) ∧
    inert.IsStableUnderRetracts ∧ active.IsStableUnderRetracts ∧
    HigherToposTheory.IsOrthogonalFactorizationSystem inert active

end HASpec
