module

public import HASpec.Ch06.S01.S01.I006
import HigherAlgebra.Excision.Differentiable

public section

open HigherAlgebra.Limits HigherAlgebra.Excision

universe u

namespace HABook

/-- Higher Algebra, Definition 6.1.1.6. Colimit functors for sequences exist and are unique up to
homotopy, and a quasicategory is differentiable exactly when sequential colimits commute with finite
limits. -/
theorem differentiableCategory : HASpec.differentiableCategory.{u} := by
  intro C _
  exact ⟨fun h ↦ ⟨HasColimitsOfShape.exists_isColimitFunctor h,
      fun _ _ hL hL' ↦ IsColimitFunctor.areHomotopic hL hL'⟩,
    fun h L _ ↦ HasFiniteLimitDiagrams.preservesFiniteLimitDiagrams_iff_isLeftExact h L,
    isDifferentiable_iff C⟩

end HABook
