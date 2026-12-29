module

public import HASpec.Ch01.S03.S01.I002
import HigherAlgebra.DGCategory.Basic

public section

universe w v u

namespace HABook

/-- Higher Algebra, Remark 1.3.1.2. -/
theorem dgIdentityCycle : HASpec.dgIdentityCycle.{w, v, u} := by
  intro k _ C Map comp one leibniz unit assoc X
  let D : HigherAlgebra.DGCategory k C :=
    ⟨Map, comp, one, leibniz _ _ _ _ _ _, (unit _ _ _).1, (unit _ _ _).2,
      assoc _ _ _ _ _ _ _ _ _ _⟩
  have h : (Map X X).d 0 (-1) (one X) = 0 := D.d_one X
  exact ⟨D.d_one_eq_add X, by rw [h, smul_zero], h⟩

end HABook
