module

public import HASpec.Ch01.S01.S02.I004
import HigherAlgebra.Additive.MatrixSum

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.Additive

universe v u

namespace HABook

/-- Higher Algebra, Remark 1.1.2.4. An invertible identity matrix makes the coproduct a biproduct,
and the matrix is then the composite of the two comparisons with the biproduct. -/
theorem directSum : HASpec.directSum.{v, u} := by
  intro A _ _ _ _ _ hi matrix
  have : ∀ X Y : A, IsIso (identityMatrix X Y) := hi
  refine ⟨fun X Y X' Y' f g => ?_, hasBinaryBiproducts_of_isIso_identityMatrix, fun X Y => ?_⟩
  · dsimp only [matrix]
    ext <;> simp
  · let := hasBinaryBiproducts_of_isIso_identityMatrix (A := A)
    exact identityMatrix_eq_isoCoprod_inv_comp_isoProd_hom X Y

end HABook
