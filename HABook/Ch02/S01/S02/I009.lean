module

public import HASpec.Ch02.S01.S02.I009
import HigherAlgebra.Operad.OperadMap

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.2.9. -/
theorem operadMapCriterion : HASpec.operadMapCriterion.{u} :=
  fun _ _ _ _ _ _ hp hq _ hF ↦
    HigherAlgebra.Operad.forall_isInertEdge_iff_forall_ρ hp.1 hq.1 hq.2.1 hF

end HABook
