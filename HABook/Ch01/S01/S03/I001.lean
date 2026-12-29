module

public import HASpec.Ch01.S01.S03.I001
import HigherAlgebra.Stable.FunctorCategory
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.1.3.1. Functors from a simplicial set to a stable quasicategory
form a stable quasicategory. -/
theorem functorStable : HASpec.functorStable.{u} := by
  intro C _ K hC
  exact ⟨HigherToposTheory.functorSimplicialSet_quasicategory K C,
    HigherAlgebra.Stable.IsStable.functorCategory K hC⟩

end HABook
