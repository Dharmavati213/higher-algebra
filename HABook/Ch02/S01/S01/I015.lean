module

public import HASpec.Ch02.S01.S01.I015
import HigherAlgebra.Operad.DirectSum

public section

universe u

namespace HABook

open HigherAlgebra.Operad

/-- Higher Algebra, Remark 2.1.1.15. -/
theorem operadObjectSequences : HASpec.operadObjectSequences.{u} := by
  intro X _ p _ _ _ _ _ _ _ _ _ h₁ h₂ h₃
  exact ⟨h₃, fun _ _ _ _ _ _ h h' ↦ IsDirectSum.exists_invStruct h₂ h h',
    fun _ _ hs ↦ HasInertLifts.exists_isDirectSum h₁ hs,
    fun _ _ _ _ _ _ h h' i ↦ IsDirectSum.exists_invStruct_component h h' i,
    fun _ _ _ _ hx hy ↦ exists_isDirectSum_append h₁ h₃ hx hy⟩

end HABook
