module

public import HigherToposTheory.Chapter1.FibrantSimplicialCategories
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import HigherToposTheory.Chapter1.SimplicialGroupFibrations

/-!
# Simplicial categories with simplicial abelian groups as mapping spaces

The simplicial set underlying a simplicial abelian group is a Kan complex. So a simplicial category
is fibrant if its mapping spaces are isomorphic to simplicial sets of this form. The composition
does not have to be additive.
-/

public section

open CategoryTheory HomotopicalAlgebra SSet.modelCategoryQuillen

universe w v

namespace HigherAlgebra.SimplicialAbelian

-- This is also `HigherAlgebra.SimplicialAbelian.kanComplex` in `HomotopyGroups.lean`. That file
-- imports the sheaf cohomology of HigherToposTheory. With it the number of modules imported here
-- would more than double, so the short proof is repeated.
private theorem kanComplex_forget (A : SimplicialObject AddCommGrpCat.{v}) :
    SSet.KanComplex
      (((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj A) := by
  let U : SSet.{v} := ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj A
  let _ (n) : AddGroup (U.obj n) := (inferInstance : AddGroup (A.obj n))
  exact SSet.kanComplex_of_map_add (X := U) fun f a b => map_add (A.map f).hom a b

/-- A simplicial set that is isomorphic to the underlying simplicial set of a simplicial abelian
group is a Kan complex. -/
theorem kanComplex_of_iso_forget {K : SSet.{v}} {A : SimplicialObject AddCommGrpCat.{v}}
    (e : K ≅ ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj A) :
    K.KanComplex := by
  have := kanComplex_forget A
  have : Fibration e.hom :=
    (HomotopicalAlgebra.fibration_iff _).2 ((fibrations SSet.{v}).of_isIso _)
  exact isFibrant_of_fibration e.hom

/-- A simplicial category is fibrant if its mapping spaces are isomorphic to underlying simplicial
sets of simplicial abelian groups. -/
theorem isFibrantSimplicialCategory_of_iso_forget {C : Type w} [EnrichedCategory SSet.{v} C]
    {A : C → C → SimplicialObject AddCommGrpCat.{v}}
    (θ : ∀ X Y : C, (X ⟶[SSet.{v}] Y) ≅
      ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (A X Y)) :
    HigherToposTheory.IsFibrantSimplicialCategory.{v, w} C :=
  fun X Y => kanComplex_of_iso_forget (θ X Y)

end HigherAlgebra.SimplicialAbelian
