module

public import HASpec.Ch02.S01.S01.I013
import HigherAlgebra.Operad.FiberProducts

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.1.13. -/
theorem operadCategoricalFibration : HASpec.operadCategoricalFibration.{u} := by
  intro X _ p _ _ _ _ _ _ _ _ h₁ h₂ h₃
  exact HigherAlgebra.Operad.IsInfinityOperad.categoricalFibrations ⟨h₁, h₂, h₃⟩

end HABook
