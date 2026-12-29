module

public import HASpec.Ch02.S01.S02.I018
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.SymmetricMonoidal

public section

open CategoryTheory

universe u

namespace HABook

/-- Higher Algebra, Example 2.1.2.18. -/
theorem symmetricMonoidalCategory : HASpec.symmetricMonoidalCategory.{u} := by
  refine ⟨HigherAlgebra.Operad.isInfinityOperad_id, fun X _ p ↦ and_congr_right fun hp ↦ ?_⟩
  rw [Category.comp_id]
  exact HigherAlgebra.Operad.isInfinityOperad_iff_forall_categoricalEquivalences hp

end HABook
