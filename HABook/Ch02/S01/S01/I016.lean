module

public import HASpec.Ch02.S01.S01.I016
import HigherAlgebra.Operad.MultimorphismSpace

public section

universe u

namespace HABook

open HigherAlgebra.Operad

/-- Higher Algebra, Notation 2.1.1.16. -/
theorem operadMultimorphismSpace : HASpec.operadMultimorphismSpace.{u} := by
  refine ⟨fun _ f ↦ HigherAlgebra.FinitePointed.preimage_none_eq_iff f, ?_⟩
  intro X _ p _ _ _ _ _ _ _ _ _ _ _ _ _ h₂ _
  exact ⟨fun N s y ↦ ⟨kanComplex_multimorphismSpace p N s y, multimorphismSpace_eq p N s y⟩,
    fun _ _ _ _ y _ _ h h' _ ↦ IsDirectSum.exists_multimorphismSpace_equivalence h₂ h h' y⟩

end HABook
