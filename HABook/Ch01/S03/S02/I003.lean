module

public import HASpec.Ch01.S03.S02.I003
import HigherAlgebra.Homology.MappingComplexHomology

public section

open HigherAlgebra

universe v u

namespace HABook

/-- Higher Algebra, Remark 1.3.2.3. The homology of the mapping complex is the group of homotopy
classes of maps to the shifted complex. -/
theorem mappingComplexHomology : HASpec.mappingComplexHomology.{v, u} := by
  intro A _ _ _ X Y C e he n
  refine ⟨exists_mappingComplex_homology_addEquiv (isoMappingComplex C e ?_) n,
    signedShiftIso Y n, signedShiftIso_hom_f Y n⟩
  rintro p q h x
  obtain rfl : q = p - 1 := by lia
  exact funext (he p x)

end HABook
