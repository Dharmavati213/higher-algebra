module

public import HASpec.Ch01.S02.S01.I003
import HigherAlgebra.Triangulated.TStructureOfPair

public section

open HigherAlgebra.Triangulated

universe v u

namespace HABook

/-- Higher Algebra, Remark 1.2.1.3. Each half of a t-structure is, up to a shift by one, the
orthogonal of the other. -/
theorem tStructureHalves : HASpec.tStructureHalves.{v, u} := by
  intro D _ _ _ _ _ _ _ t
  refine ⟨fun X => ?_, fun X => ?_, fun n X => ?_, fun n X => ?_,
    fun _ => tStructure_eq_of_le_zero, fun _ => tStructure_eq_of_ge_zero⟩
  · dsimp only
    rw [map_shiftFunctor_ge_zero t (-1) 1 rfl]
    exact ge_iff_forall_eq_zero t 0 1 rfl X
  · dsimp only
    rw [map_shiftFunctor_le_zero t 1 (-1) rfl]
    exact le_iff_forall_eq_zero t (-1) 0 rfl X
  · dsimp only
    rw [map_shiftFunctor_ge_zero t (n - 1) (-n + 1) (by lia),
      map_shiftFunctor_le_zero t n (-n) (by lia)]
    exact ge_iff_forall_eq_zero t (-n) (-n + 1) rfl X
  · dsimp only
    rw [map_shiftFunctor_le_zero t (n + 1) (-n - 1) (by lia),
      map_shiftFunctor_ge_zero t n (-n) (by lia)]
    exact le_iff_forall_eq_zero t (-n - 1) (-n) (by lia) X

end HABook
