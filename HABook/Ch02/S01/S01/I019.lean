module

public import HASpec.Ch02.S01.S01.I019
import HigherAlgebra.Operad.Examples

public section

universe u

namespace HABook

/-- Higher Algebra, Example 2.1.1.19. The morphisms with at most one preimage for each ordinary
element form the ∞-operad `𝔼₀`. -/
theorem e0Operad : HASpec.e0Operad.{u} :=
  ⟨inferInstanceAs HigherAlgebra.FinitePointed.atMostOnePreimage.IsMultiplicative,
    HigherAlgebra.Operad.isInfinityOperad_atMostOnePreimage⟩

end HABook
