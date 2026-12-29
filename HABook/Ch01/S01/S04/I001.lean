module

public import HASpec.Ch01.S01.S04.I001
import HigherAlgebra.Stable.ExactFunctor

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.1.4.1. For a functor between stable quasicategories, left
exactness, right exactness and exactness are equivalent. -/
theorem exactFunctor : HASpec.exactFunctor.{u} := by
  intro C D _ _ hC hD F
  exact ⟨HigherAlgebra.Stable.isExact_tfae hC hD F,
    HigherAlgebra.Stable.preservesFiniteLimits_iff_isLeftExact hC,
    HigherAlgebra.Stable.preservesFiniteColimits_iff_isRightExact hC⟩

end HABook
