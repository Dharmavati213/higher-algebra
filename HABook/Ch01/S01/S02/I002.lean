module

public import HASpec.Ch01.S01.S02.I002
import HigherAlgebra.Additive.AbelianCriterion

public section

universe v u

namespace HABook

/-- Higher Algebra, Remark 1.1.2.2. -/
theorem abelianCategory : HASpec.abelianCategory.{v, u} := by
  intro A _ _ _
  exact HigherAlgebra.Additive.nonempty_abelian_iff A

end HABook
