module

public import HASpec.Ch02.S01.S01.I020
import HigherAlgebra.Operad.Examples

public section

universe u

namespace HABook

/-- Higher Algebra, Example 2.1.1.20. The inert morphisms form the trivial ∞-operad. -/
theorem trivialOperad : HASpec.trivialOperad.{u} :=
  ⟨inferInstanceAs HigherAlgebra.FinitePointed.inert.IsMultiplicative,
    HigherAlgebra.Operad.isInfinityOperad_inert⟩

end HABook
