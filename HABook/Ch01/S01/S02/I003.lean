module

public import HASpec.Ch01.S01.S02.I003
import HigherAlgebra.Additive.MatrixSum

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.Additive

universe v u

namespace HABook

/-- Higher Algebra, Remark 1.1.2.3. -/
theorem compositionBilinear : HASpec.compositionBilinear.{v, u} := by
  intro A _ _ _ _ _ hi _ H
  have : ∀ X Y : A, IsIso (identityMatrix X Y) := hi
  exact ⟨fun _ _ _ => matrixSum_comp, fun _ _ _ => comp_matrixSum,
    exists_preadditive_add_eq_matrixSum H⟩

end HABook
