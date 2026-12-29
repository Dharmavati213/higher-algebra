module

public import HigherAlgebra.DGCategory.Functor
public import HigherAlgebra.DGCategory.SimplicialCategory

/-!
# The simplicial functor of a differential graded functor

A differential graded functor `F` from `D` to `E` induces a simplicial functor from
`D.simplicialCategory` to `E.simplicialCategory`. On objects it is `F.obj`. On the mapping spaces it
sends a normalized family to its image under the chain map `F.map X Y`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.DoldKan
open scoped Simplicial

universe w₁ w₂ v u

namespace HigherAlgebra.DGFunctor

variable {k : Type u} [CommRing k] {C₁ : Type w₁} {C₂ : Type w₂}
  {D : DGCategory.{w₁, v} k C₁} {E : DGCategory.{w₂, v} k C₂} (F : DGFunctor D E)

/-- The simplicial functor of a differential graded functor. -/
def simplicialFunctor :
    @EnrichedFunctor SSet.{v} _ _ C₁ D.simplicialCategory C₂ E.simplicialCategory :=
  letI := D.simplicialCategory
  letI := E.simplicialCategory
  { obj := F.obj
    map := fun X Y => (normalizedFamiliesFunctor k).map (F.map X Y)
    map_id := fun X => normalizedFamilies_hom_ext fun _ _ =>
      (SimplexFamily.map_unit _ _).trans (congrArg _ (F.map_one X))
    map_comp := fun X Y Z => normalizedFamilies_hom_ext fun _ x =>
      SimplexFamily.map_prod_eq (b := D.compPairing X Y Z)
        (fun _ _ _ h g f => F.map_comp h g f) x.2.1 x.1.1 }

end HigherAlgebra.DGFunctor
