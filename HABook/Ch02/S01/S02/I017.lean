module

public import HASpec.Ch02.S01.S02.I017
import HigherAlgebra.Fibrations.ClassifierBaseChange

public section

open CategoryTheory Limits HigherToposTheory

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.2.17. The underlying coCartesian fibration admits
a classifier, and each value is equivalent to the category of objects of that color. -/
theorem monoidalUnderlyingFibration : HASpec.monoidalUnderlyingFibration.{u} := by
  intro O _ r _ X _ p hp one O₁ X₁ p₁
  have sq := IsPullback.of_hasPullback p (pullback.fst r one)
  have h : IsCocartesianFibration p₁ := isCocartesianFibration_of_isPullback sq hp.1
  exact ⟨h, exists_classifiesCocartesianFibration h,
    fun _ hχ T => HigherAlgebra.Fibrations.classifierValue_of_isPullback sq hχ T⟩

end HABook
