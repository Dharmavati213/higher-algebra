module

public import HASpec.Ch02.S01.S02.I010
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.OperadFibration

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 2.1.2.10. -/
theorem operadFibration : HASpec.operadFibration.{u} :=
  ⟨fun _ _ _ _ _ _ _ _ _ ↦ HigherAlgebra.Operad.isOperadFibration_iff_exists_edge,
    ⟨HigherAlgebra.Operad.isInfinityOperad_id,
      fun _ _ _ ↦ HigherAlgebra.Operad.IsInfinityOperad.isOperadFibration⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ HigherAlgebra.Operad.IsOperadFibration.comp⟩

end HABook
