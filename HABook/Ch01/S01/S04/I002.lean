module

public import HASpec.Ch01.S01.S04.I002
import HigherAlgebra.Stable.HomotopyPullback

public section

open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.1.4.2. A homotopy pullback of stable quasicategories along exact
functors is stable, its projections are exact, and exactness of a functor to it is tested on the
two components. -/
theorem stablePullback : HASpec.stablePullback.{u} := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ h hC hD' hD hF hG
  exact ⟨isStable_of_isJoyalHomotopyPullback h hC hD' hD hF hG,
    ⟨isExact_snd_of_isJoyalHomotopyPullback h hC hD' hD hF hG,
      isExact_fst_of_isJoyalHomotopyPullback h hC hD' hD hF hG⟩,
    fun _ _ _ H => (isExact_iff_of_isJoyalHomotopyPullback h hC hD' hD hF hG H).trans and_comm⟩

end HABook
