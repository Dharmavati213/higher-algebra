module

public import HASpec.Ch01.S01.S02.I001
import HigherAlgebra.Additive.MatrixSum

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.Additive

universe v u

namespace HABook

/-- Higher Algebra, Definition 1.1.2.1, compared with Mathlib's `Preadditive`. -/
theorem additiveCategory : HASpec.additiveCategory.{v, u} := by
  intro A _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨_, hc, hz, hm, hi, H⟩
    exact ⟨inferInstance, (nonempty_preadditive_iff A).2 ⟨hc, hz, hm, hi, H⟩⟩
  · rintro ⟨_, h⟩
    exact ⟨inferInstance, (nonempty_preadditive_iff A).1 h⟩
  · intro _ _ _ _ hi X Y
    have : ∀ X Y : A, IsIso (identityMatrix X Y) := hi
    exact ⟨matrixSum_assoc, matrixSum_comm, matrixSum_zero⟩
  · intro _ _ _ hi X Y f g
    have : ∀ X Y : A, IsIso (identityMatrix X Y) := hi
    exact add_eq_matrixSum f g

end HABook
