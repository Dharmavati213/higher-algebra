module

public import HASpec.Ch01.S01.S03.I004
import HigherAlgebra.Stable.FiniteLimits

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.1.3.4. A pointed quasicategory is stable exactly when it has
finite limits and colimits and its pushout squares are its pullback squares. This is also the
definition by pullbacks and pushouts. -/
theorem stableCharacterization : HASpec.stableCharacterization.{u} := by
  intro C _ hC
  exact ⟨HigherAlgebra.Stable.isStable_iff_finite_limits_and_colimits.trans (and_iff_right hC),
    HigherAlgebra.Stable.isStable_iff_isStableQuasicategory⟩

end HABook
