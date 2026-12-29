module

public import HASpec.Ch01.S02.S01.I001
import HigherAlgebra.Triangulated.TStructureOfPair

public section

universe v u

namespace HABook

/-- Higher Algebra, Definition 1.2.1.1, compared with Mathlib's `TStructure`. -/
theorem tStructure : HASpec.tStructure.{v, u} := by
  intro D _ _ _ _ _ _ _
  exact ⟨fun P Q => (HigherAlgebra.Triangulated.exists_tStructure_iff P Q).symm,
    fun _ _ => HigherAlgebra.Triangulated.tStructure_ext⟩

end HABook
