module

public import HASpec.Ch02.S01.S01.I025
import HigherAlgebra.ColoredOperad.Simplicial.NerveFiber

public section

universe u v

namespace HABook

open CategoryTheory HigherAlgebra SimplicialColoredOperad

/-- Higher Algebra, Remark 2.1.1.25. The nerve of the underlying simplicial category is the fiber of
the operadic nerve over `⟨1⟩`. -/
theorem operadicNerveFiber : HASpec.operadicNerveFiber.{u, v} := by
  intro O Mul one comp H
  let S : SimplicialColoredOperad O Mul := ⟨one, @comp, H.1, fun n ↦ (H.2 n).1,
    fun n ↦ (H.2 n).2.1, fun n ↦ (H.2 n).2.2⟩
  let C := Operators.enrichedCategory (S := S)
  let D := S.underlyingEnrichedCategory
  exact ⟨C.id_comp, C.comp_id, C.assoc, D.id_comp, D.comp_id, D.assoc, S.inclusion.map_id,
    S.inclusion.map_comp, S.operadicNerveProjection, SSet.stdSimplex.isTerminalObj₀.from _,
    S.operadicNerveProjection_app_one, S.isPullback_inclusion _⟩

end HABook
