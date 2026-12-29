module

public import HASpec.Ch02.S01.S01.I022
import HigherAlgebra.ColoredOperad.Simplicial.Operators

public section

universe u v w

namespace HABook

open HigherAlgebra SimplicialColoredOperad

/-- Higher Algebra, Notation 2.1.1.22. The mapping simplicial sets, the identities and the
composition of the statement form exactly one simplicial category, the simplicial category of
operators. -/
theorem simplicialCategoryOfOperators : HASpec.simplicialCategoryOfOperators.{u, v, w} := by
  intro O Mul one comp H Obj Map id mul
  let S : SimplicialColoredOperad O Mul := ⟨one, @comp, H.1, fun n ↦ (H.2 n).1,
    fun n ↦ (H.2 n).2.1, fun n ↦ (H.2 n).2.2⟩
  exact Operators.existsUnique_enrichedCategory S

end HABook
