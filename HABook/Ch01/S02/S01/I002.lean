module

public import HASpec.Ch01.S02.S01.I002
import HigherAlgebra.Triangulated.TStructureOfPair

public section

open HigherAlgebra.Triangulated

universe v u

namespace HABook

/-- Higher Algebra, Notation 1.2.1.2. The shifts of the two classes at zero are the classes of
Mathlib's t-structure at the opposite index. -/
theorem tStructureIndexing : HASpec.tStructureIndexing.{v, u} := by
  intro D _ _ _ _ _ _ _ t
  refine ⟨fun n => map_shiftFunctor_le_zero t n _ (by lia),
    fun n => map_shiftFunctor_ge_zero t n _ (by lia), fun m n h => ?_, fun m n h => ?_⟩
  · dsimp only
    rw [map_shiftFunctor_le_zero t n (-n) (by lia), map_shiftFunctor_le_zero t m (-m) (by lia)]
    exact t.le_monotone (by lia)
  · dsimp only
    rw [map_shiftFunctor_ge_zero t n (-n) (by lia), map_shiftFunctor_ge_zero t m (-m) (by lia)]
    exact t.ge_antitone (by lia)

end HABook
