module

public import HASpec.Ch02.S01.S01.I027
import HigherAlgebra.ColoredOperad.Simplicial.Fibrant
import HigherAlgebra.ColoredOperad.Simplicial.InfinityOperad

public section

universe u v

namespace HABook

open CategoryTheory HigherAlgebra SimplicialColoredOperad

/-- Higher Algebra, Proposition 2.1.1.27. The operadic nerve of a fibrant simplicial colored operad
is an ∞-operad. -/
theorem operadicNerveInfinityOperad : HASpec.operadicNerveInfinityOperad.{u, v} := by
  intro O Mul one comp H hKan
  let S : SimplicialColoredOperad O Mul := ⟨one, @comp, H.1, fun n ↦ (H.2 n).1,
    fun n ↦ (H.2 n).2.1, fun n ↦ (H.2 n).2.2⟩
  have hS : S.IsFibrant := hKan
  let C := Operators.enrichedCategory (S := S)
  have hq := hS.quasicategory_operadicNerve
  have h : Operad.IsInfinityOperad S.operadicNerveProjection :=
    hS.isInfinityOperad_operadicNerveProjection
  exact ⟨C.id_comp, C.comp_id, C.assoc, hq, S.operadicNerveProjection,
    S.operadicNerveProjection_app_one, h.1, h.2.1, h.2.2⟩

end HABook
