module

public import HASpec.Ch02.S01.S01.I014
import HigherAlgebra.Operad.FiberProducts

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.1.14. -/
theorem operadFiberProducts : HASpec.operadFiberProducts.{u} := by
  intro X _ p _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
  exact ⟨HigherAlgebra.Operad.hasSegalObjects_iff_forall_categoricalEquivalences h₁ h₂,
    HigherAlgebra.Operad.hasSegalObjects_iff_exists_categoricalEquivalences h₁ h₂,
    fun _ _ hF ↦ HigherAlgebra.Operad.HasSegalMappingSpaces.isFullyFaithful_lift h₂ hF,
    fun h₃ _ _ hF ↦ HigherAlgebra.Operad.HasSegalObjects.isEssentiallySurjective_lift h₃ hF⟩

end HABook
