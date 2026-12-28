module

public import HASpec.Ch01.S01.S01.I002
import HigherAlgebra.Pointed.InitialFinal

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 1.1.1.2. -/
theorem pointedCriterion : HASpec.pointedCriterion.{u} := by
  intro C _
  exact HigherAlgebra.Pointed.isPointed_iff_exists_final_to_initial C

end HABook
