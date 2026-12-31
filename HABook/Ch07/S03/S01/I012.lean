module

public import HASpec.Ch07.S03.S01.I012
import HigherAlgebra.Presentable.FibrationLimits

public section

open HigherAlgebra.Presentable

universe u

namespace HABook

/-- Higher Algebra, Proposition 7.3.1.12. A small cocone in a tangent bundle is colimiting
exactly when it is relatively colimiting over target evaluation and its projection is
colimiting. The dual criterion holds for small limit cones. -/
theorem tangentBundleLimitsColimits : HASpec.tangentBundleLimitsColimits.{u} := by
  intro C _ hC TC _ e he p
  exact ⟨fun _ _ q => isColimitDiagram_iff_of_presentableFibration hC he.2.1 q,
    fun _ _ q => isLimitDiagram_iff_of_presentableFibration hC he.2.1 q⟩

end HABook
