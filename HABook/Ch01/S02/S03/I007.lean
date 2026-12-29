module

public import HASpec.Ch01.S02.S03.I007
import HigherAlgebra.DoldKan.FullyFaithful

public section

open HigherAlgebra.DoldKan

universe v u

namespace HABook

/-- Higher Algebra, Theorem 1.2.3.7, for Mathlib's functor `Γ₀`. -/
theorem doldKanCorrespondence : HASpec.doldKanCorrespondence.{v, u} := by
  intro A _ _ _
  exact ⟨(full_and_faithful_gamma A).1, (full_and_faithful_gamma A).2,
    fun _ => isEquivalence_gamma A⟩

end HABook
