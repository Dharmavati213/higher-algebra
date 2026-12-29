module

public import HASpec.Ch01.S03.S02.I012
import HigherToposTheory.Chapter1.SimplicialGroupFibrations

public section

open CategoryTheory

universe u

namespace HABook

/-- Higher Algebra, Corollary 1.3.2.12: the horn filling theorem for simplicial groups, applied to
the addition in each degree. -/
theorem simplicialGroupKan : HASpec.simplicialGroupKan.{u} := by
  intro A
  let _ (n : SimplexCategoryᵒᵖ) :
      AddGroup ((((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{u})).obj A).obj n) :=
    inferInstanceAs (AddGroup (A.obj n))
  exact SSet.kanComplex_of_map_add fun f a b => map_add (A.map f).hom a b

end HABook
