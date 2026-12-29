module

public import HASpec.Ch01.S01.S01.I009
import HigherAlgebra.Stable.StableQuasicategory

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 1.1.1.9. The printed conditions agree with the conditions for limit
cones and colimit cocones, can be tested through one zero object, and are invariant under
equivalences. -/
theorem stableCategory : HASpec.stableCategory.{u} := by
  intro C _
  exact ⟨HigherAlgebra.Stable.isStable_iff_isFiberSquare_iff_isCofiberSquare,
    fun _ hz => HigherAlgebra.Stable.isStable_iff_of_isZero hz,
    fun _ _ _ hF => HigherAlgebra.Stable.isStable_iff_of_categoricalEquivalences hF⟩

end HABook
