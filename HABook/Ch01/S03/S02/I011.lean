module

public import HASpec.Ch01.S03.S02.I011
import HigherAlgebra.SimplicialAbelian.KanFibration

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.3.2.11. Kan fibrations of simplicial abelian groups are detected
on normalized chain complexes in positive degrees. -/
theorem kanFibrationNormalized : HASpec.kanFibrationNormalized.{u} := fun f =>
  ⟨HigherAlgebra.SimplicialAbelian.fibration_toSSet_map_iff f,
    HigherAlgebra.SimplicialAbelian.normalizedMooreComplex_map_surjective_iff f⟩

end HABook
