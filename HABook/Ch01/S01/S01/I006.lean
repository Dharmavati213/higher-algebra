module

public import HASpec.Ch01.S01.S01.I006
import HABook.Ch01.S01.S01.I004
import HigherAlgebra.Limits.SquareComparison

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 1.1.1.6. Fix the whole right edge of a fiber sequence
or the whole top edge of a cofiber sequence to be the given morphism. -/
theorem fixedEdgeFibers : HASpec.fixedEdgeFibers.{u} := by
  intro C _ hC g σ triangle s cone cocone
  obtain ⟨_, _, hfiber, hcofiber⟩ := triangleSequences C hC σ
  refine ⟨and_congr hfiber ?_, and_congr hcofiber ?_⟩
  · exact (congrArg (· = g) (HigherAlgebra.Limits.squareRightEdge σ).symm).to_iff
  · exact (congrArg (· = g) (HigherAlgebra.Limits.squareTopEdge σ).symm).to_iff

end HABook
