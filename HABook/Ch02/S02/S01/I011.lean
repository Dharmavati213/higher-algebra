module

public import HASpec.Ch02.S02.S01.I011
import HigherAlgebra.Localization.CocartesianFibration

public section

universe u

namespace HABook

/-- Higher Algebra, Lemma 2.2.1.11. A coCartesian fibration that is compatible with localization
functors on its source and base restricts to a coCartesian fibration of the localizations. -/
theorem localizationCocartesianFibration : HASpec.localizationCocartesianFibration.{u} :=
  @HigherAlgebra.Localization.isCocartesianFibration_essentialImage

end HABook
