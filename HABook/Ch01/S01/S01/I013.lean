module

public import HASpec.Ch01.S01.S01.I013
import HigherAlgebra.Stable.StableQuasicategory
import HigherToposTheory.Chapter2.OneSidedFibrationDuality

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 1.1.1.13. The opposite of a quasicategory is a quasicategory, and one of
the two is stable exactly when the other is. -/
theorem oppositeStable : HASpec.oppositeStable.{u} := by
  intro C _
  exact ⟨HigherToposTheory.quasicategory_op, HigherAlgebra.Stable.isStable_op_iff.symm⟩

end HABook
