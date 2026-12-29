module

public import HASpec.Ch01.S01.S01.I005
import HigherAlgebra.Limits.SquareSimplices

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 1.1.1.5. The correspondence holds for all squares, so the zero object at
the vertex 01 is only carried along. -/
theorem triangleData : HASpec.triangleData.{u} := by
  intro C _ _ vertex
  exact ⟨fun σ _ => HigherAlgebra.Limits.exists_compStruct_of_square σ,
    fun _ s t => HigherAlgebra.Limits.existsUnique_square_of_compStruct s t⟩

end HABook
