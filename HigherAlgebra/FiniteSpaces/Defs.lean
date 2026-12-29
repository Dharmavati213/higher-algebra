module

public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter5.ColimitClosure
public import HigherToposTheory.Chapter7.PointedObjects

/-!
# Finite spaces and pointed finite spaces

[Higher Algebra, Notation 1.4.2.5](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=141).
The generator is the one-point Kan complex, final by
`HigherToposTheory.isFinal_onePointSpace`. We close under finite colimits without
adjoining retracts. Passing to the idempotent completion would give the compact
spaces of Warning 1.4.2.7.
-/

public section

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.FiniteSpaces

/-- A space is finite if it belongs to the closure of the point under colimits
indexed by finite simplicial sets. -/
@[expose] def IsFiniteSpace : ObjectProperty spaces.{u}.HomotopyCategory :=
  colimitClosure (fun K ↦ K.Finite) onePointSpaceVertex

/-- The smallest full subcategory of spaces containing the point and stable
under finite colimits. -/
@[expose] def finiteSpaces : spaces.{u}.Subcomplex :=
  fullSubcategory _ IsFiniteSpace

/-- Pointed objects of the ∞-category of finite spaces, with final source
in that ∞-category. -/
@[expose] noncomputable def pointedFiniteSpaces :
    ((ihom (Δ[1] : SSet.{u + 1})).obj (finiteSpaces.{u} : SSet.{u + 1})).Subcomplex :=
  pointedObjects (finiteSpaces.{u} : SSet.{u + 1})

end HigherAlgebra.FiniteSpaces
