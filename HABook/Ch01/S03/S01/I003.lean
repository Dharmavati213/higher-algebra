module

public import HASpec.Ch01.S03.S01.I003
import HigherAlgebra.DGCategory.Basic

public section

universe w v u' u

namespace HABook

/-- Higher Algebra, Remark 1.3.1.3, for any homomorphism of commutative rings. -/
theorem dgRestrictScalars : HASpec.dgRestrictScalars.{w, v, u', u} := by
  intro k k' _ _ φ C Map comp one leibniz unit assoc
  let D : HigherAlgebra.DGCategory k' C :=
    ⟨Map, comp, one, leibniz _ _ _ _ _ _, (unit _ _ _).1, (unit _ _ _).2,
      assoc _ _ _ _ _ _ _ _ _ _⟩
  let D' := D.restrictScalars φ
  exact ⟨D'.Map, D'.comp, D'.one, D.restrictScalarsEquiv φ _ _ _,
    fun _ _ _ => D.restrictScalarsEquiv_smul φ, fun _ _ p => D.restrictScalarsEquiv_d φ p (p - 1),
    fun _ _ _ _ _ _ => D.restrictScalarsEquiv_comp φ, D.restrictScalarsEquiv_one φ,
    fun _ _ _ _ _ _ => D'.leibniz, fun _ _ _ => ⟨D'.comp_one, D'.one_comp⟩,
    fun _ _ _ _ _ _ _ _ _ _ => D'.assoc⟩

end HABook
