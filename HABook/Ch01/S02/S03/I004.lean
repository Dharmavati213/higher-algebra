module

public import HASpec.Ch01.S02.S03.I004
import HigherAlgebra.Homology.IntTruncation
import Mathlib.Algebra.Homology.ShortComplex.Abelian

public section

open HigherAlgebra.Homology

universe v u

namespace HABook

/-- Higher Algebra, Remark 1.2.3.4. The two truncations in degree zero are adjoint to the
inclusions, and the counit and the unit have the stated terms. -/
theorem chainTruncation : HASpec.chainTruncation.{v, u} := by
  intro A _ _
  exact ⟨⟨isLeftAdjoint_ι_isZero_of_lt A 0, fun _ adj M =>
      ⟨(counit_f_isZero_of_lt 0 adj M).1, (counit_f_isZero_of_lt 0 adj M).2 (-1) rfl⟩⟩,
    isRightAdjoint_ι_isZero_of_gt A 0, fun _ adj M =>
      ⟨(unit_f_isZero_of_gt 0 adj M).1, (unit_f_isZero_of_gt 0 adj M).2 1 rfl⟩⟩

end HABook
