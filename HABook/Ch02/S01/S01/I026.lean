module

public import HASpec.Ch02.S01.S01.I026
import HigherAlgebra.ColoredOperad.Simplicial.Fibrant

public section

universe u v w

namespace HABook

open HigherAlgebra SimplicialColoredOperad

/-- Higher Algebra, Definition 2.1.1.26. A simplicial colored operad is fibrant if and only if its
simplicial category of operators is fibrant. -/
theorem fibrantSimplicialColoredOperad : HASpec.fibrantSimplicialColoredOperad.{u, v, w} := by
  intro O Mul one comp H
  let S : SimplicialColoredOperad O Mul := ⟨one, @comp, H.1, fun n ↦ (H.2 n).1,
    fun n ↦ (H.2 n).2.1, fun n ↦ (H.2 n).2.2⟩
  let C := Operators.enrichedCategory (S := S)
  exact ⟨C.id_comp, C.comp_id, C.assoc, isFibrant_iff_isFibrantSimplicialCategory (S := S)⟩

end HABook
