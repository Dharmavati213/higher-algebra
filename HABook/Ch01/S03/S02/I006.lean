module

public import HASpec.Ch01.S03.S02.I006
import HigherAlgebra.Homology.BoundedChainComplex

public section

open CategoryTheory HigherAlgebra.Homology

universe v u

namespace HABook

/-- Higher Algebra, Notation 1.3.2.6. The two classes of bounded chain complexes, compared with
Mathlib's bounded cochain complexes. -/
theorem boundedComplexes : HASpec.boundedComplexes.{v, u} := by
  intro A _ _ _
  let E := ChainComplex.cochainComplexEquivalence A
  exact ⟨fun M => ⟨boundedBelow_iff M, boundedAbove_iff M⟩,
    ⟨E.congrFullSubcategory (Q := CochainComplex.minus A) (inverseImage_minus A), ⟨Iso.refl _⟩⟩,
    ⟨E.congrFullSubcategory (Q := CochainComplex.plus A) (inverseImage_plus A), ⟨Iso.refl _⟩⟩⟩

end HABook
