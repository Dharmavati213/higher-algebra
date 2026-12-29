module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.FinitePointed.Zero

@[expose] public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 2.3.1.5, p. 244. An object of an ∞-operad is final precisely
when its image is the singleton pointed set. There is always such an object.
Finality here is in the total ∞-category, with no restriction to inert morphisms. -/
def finalObjectsOfOperad : Prop :=
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}), IsInfinityOperad p →
    (∀ x : X _⦋0⦌, IsFinal X x ↔ p.app (op ⦋0⦌) x = FinitePointed.zeroVertex) ∧
      ∃ x : X _⦋0⦌, p.app (op ⦋0⦌) x = FinitePointed.zeroVertex ∧ IsFinal X x

end HASpec
