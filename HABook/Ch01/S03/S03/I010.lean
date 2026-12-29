module

public import HASpec.Ch01.S03.S03.I010
import HigherAlgebra.Limits.FiniteColimitsOfRealizations
import HigherAlgebra.Limits.RealizationsOfFiniteColimits
import HigherToposTheory.Chapter5.RightExactColimits
import LeanFormalizations.Quasicategories.CardinalSmallness

public section

open HigherToposTheory HigherAlgebra.Limits

universe u

namespace HABook

/-- Higher Algebra, Lemma 1.3.3.10. Finite coproducts and geometric realizations give all finite
colimits. For `n`-categories the converse holds. -/
theorem rightExactGeometricRealization : HASpec.rightExactGeometricRealization.{u} :=
  ⟨fun _ _ hC hr K _ ↦ hasColimitsOfShape_of_finite hC hr K,
    fun _ _ hC h ↦ hC.hasColimitsOfShape_simplicialObjectShape h,
    fun _ _ _ _ F hC hr _ _ ↦ ⟨isRightExact_of_preserves F hC hr, fun _ hnC hnD hF ↦
      ⟨fun _ _ _ hc ↦ hF.isColimitDiagram_postcomp
          ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff _).2 inferInstance) hc,
        hF.preservesColimitsOfShape_simplicialObjectShape hnC hnD⟩⟩⟩

end HABook
