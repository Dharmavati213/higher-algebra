module

public import HASpec.Ch01.S03.S03.I009
import HigherAlgebra.Projective.RightExactExtension

public section

open HigherAlgebra.ProjectiveObjects

universe v v' u u'

namespace HABook

/-- Higher Algebra, Lemma 1.3.3.9. The restriction functor of the statement is the functor
`HigherAlgebra.ProjectiveObjects.rightExactRestriction`. -/
theorem rightExactProjectiveRestriction :
    HASpec.rightExactProjectiveRestriction.{v, v', u, u'} := by
  intro A _ _ _ B _ _
  exact ⟨fun F ↦ ((rightExactRestriction A B).obj F).property,
    isEquivalence_rightExactRestriction⟩

end HABook
