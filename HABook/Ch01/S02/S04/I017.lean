module

public import HASpec.Ch01.S02.S04.I017
import HigherAlgebra.SimplexCategory.InjectiveSimplices
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.CofinalPushouts

public section

open HigherToposTheory

universe u

namespace HABook

/-- Higher Algebra, Lemma 1.2.4.17. The second clause follows from the first by duality. -/
theorem injectiveSimplicesCofinal : HASpec.injectiveSimplicesCofinal.{u} := by
  intro n
  have h := HigherAlgebra.SimplexCategory.isCofinal_opFunctor_map_nerveMap_injectiveSource.{u} n
  exact ⟨h, fun _ q hq ↦ (isLeftCofinal_iff_isCofinal_opFunctor _).2 h q
    ((isLeftFibration_iff_leftFibrations q).1 hq)⟩

end HABook
