module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

@[expose] public section

open CategoryTheory

universe u

namespace HASpec

/-- Higher Algebra, Corollary 1.3.2.12. The underlying simplicial set of a simplicial abelian
group is a Kan complex.

Mathlib's `KanComplex` says that the map to the terminal simplicial set has the right lifting
property for the horn inclusions `Λ[n + 1, i] ⟶ Δ[n + 1]` with `0 ≤ i ≤ n + 1`. -/
def simplicialGroupKan : Prop :=
  ∀ A : SimplicialObject AddCommGrpCat.{u},
    SSet.KanComplex (((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{u})).obj A)

end HASpec
