module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Category.Pointed

/-!
# Finite pointed sets

The base category of HA 2.1.1.7–10 has one object for each number of ordinary
elements. Its arrows may send any ordinary element to the basepoint.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HigherAlgebra

/-- The object ⟨n⟩ of Fin∗ has basepoint `none` and ordinary elements indexed by `Fin n`. -/
structure FinitePointed : Type u where
  obj ::
  /-- The number of elements other than the basepoint. -/
  arity : ℕ

namespace FinitePointed

instance instCategory : SmallCategory FinitePointed.{u} where
  Hom X Y := Pointed.Hom
    (Pointed.of (none : Option (ULift.{u} (Fin X.arity))))
    (Pointed.of (none : Option (ULift.{u} (Fin Y.arity))))
  id _ := Pointed.Hom.id _
  comp f g := Pointed.Hom.comp f g

/-- The simplicial set N(Fin∗) over which an ∞-operad is defined. -/
abbrev nerve : SSet.{u} := CategoryTheory.nerve FinitePointed.{u}

end FinitePointed

end HigherAlgebra
