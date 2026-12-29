module

public import HASpec.Ch01.S02.S03.I008
import HigherAlgebra.SemiSimplicial.AlternatingFaceMapComplex
import HigherAlgebra.SimplexCategory.CodimensionOne

public section

open HigherAlgebra.SemiSimplicial

universe v u

namespace HABook

/-- Higher Algebra, Definition 1.2.3.8. The alternating sum of the faces is a differential for every
semisimplicial object, by the simplicial identity for the faces. -/
theorem unnormalizedComplex : HASpec.unnormalizedComplex.{v, u} := by
  refine ⟨fun n i f =>
    HigherAlgebra.SimplexCategory.notMem_range_iff_eq_succAboveOrderEmb i _, ?_⟩
  intro A _ _ _
  exact ⟨differential_comp_differential, alternatingFaceMapComplex_d,
    alternatingFaceMapComplex_toSimplexCategory⟩

end HABook
