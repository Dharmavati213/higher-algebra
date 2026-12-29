module

public import HASpec.Ch01.S03.S01.I005
import HigherAlgebra.DGCategory.HomotopyCategory

public section

open HigherAlgebra

universe w v u

namespace HABook

/-- Higher Algebra, Remark 1.3.1.5. -/
theorem dgHomotopyCategory : HASpec.dgHomotopyCategory.{w, v, u} := by
  intro k _ C Map comp one leibniz unit assoc _ _ _
  let D : DGCategory k C :=
    ⟨Map, comp, one, leibniz _ _ _ _ _ _, (unit _ _ _).1, (unit _ _ _).2,
      assoc _ _ _ _ _ _ _ _ _ _⟩
  exact ⟨fun _ _ => DGCategory.d_mem_zeroCycles (D := D),
    fun _ _ => DGCategory.homotopyClass_eq_iff (D := D),
    fun X Y => exists_cyclesQuotientEquivHomology (Map X Y), D.oneCycle,
    fun g f => DGCategory.compCycles (D := D) g f, fun _ => rfl, fun _ _ _ _ _ => rfl,
    D.existsUnique_homotopyComp, D.homotopyCategory, Equiv.refl _, fun _ => rfl,
    fun _ _ _ _ _ => rfl⟩

end HABook
