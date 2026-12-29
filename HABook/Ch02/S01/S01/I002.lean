module

public import HASpec.Ch02.S01.S01.I002
import HigherAlgebra.ColoredOperad.Category

public section

universe u v w

namespace HABook

/-- Higher Algebra, Remark 2.1.1.2. The operations with one input form a category. -/
theorem coloredOperadCategory : HASpec.coloredOperadCategory.{u, v, w} :=
  fun _ _ one comp h ↦
    HigherAlgebra.ColoredOperad.existsUnique_category ⟨one, @comp, h.1, h.2.1, h.2.2⟩

end HABook
