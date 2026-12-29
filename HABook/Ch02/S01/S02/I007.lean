module

public import HASpec.Ch02.S01.S02.I007
import HigherAlgebra.Operad.AlgebraCategory

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 2.1.2.7. -/
theorem operadMap : HASpec.operadMap.{u} :=
  ⟨fun _ _ _ _ p q _ _ ↦ ⟨fun _ ↦ HigherAlgebra.Operad.isOperadMap_iff_exists_mem,
      HigherAlgebra.Operad.isClosedUnderIsomorphisms_operadMapProperty,
      HigherAlgebra.Operad.quasicategory_algebraSubcomplex p q⟩,
    fun _ _ p _ ↦ HigherAlgebra.Operad.IsOperadMap.id p,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ HigherAlgebra.Operad.IsOperadMap.comp⟩

end HABook
