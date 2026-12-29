module

public import HASpec.Ch01.S02.S03.I014
import HigherAlgebra.SimplicialAbelian.HomotopyGroups

public section

open HigherAlgebra.SimplicialAbelian

universe u

namespace HABook

/-- Higher Algebra, Remark 1.2.3.14. The homotopy groups of a simplicial abelian group are the
homology groups of its normalized chain complex. -/
theorem simplicialAbelianGroups : HASpec.simplicialAbelianGroups.{u} := by
  intro A X pt π cl val IsInduced N incl
  exact ⟨kanComplex A, injective_val A, range_val_zero A, range_val_succ A,
    homotopyAddCommGroup A, fun _ => eq_homotopyAddCommGroup_iff A,
    fun _ => homotopyGroup_add_eq_mul A,
    fun n => ⟨homotopyGroupEquivHomology A n, homotopyGroupEquivHomology_mk A⟩⟩

end HABook
