module

public import HASpec.Ch02.S01.S01.I023
import HigherAlgebra.ColoredOperad.Simplicial.Operators
import HigherAlgebra.SimplicialCategory.NerveLowSimplices

public section

universe u v

namespace HABook

open CategoryTheory HigherAlgebra HigherToposTheory SimplicialColoredOperad

/-- Higher Algebra, Definition 2.1.1.23. The simplices of dimension at most two of the operadic
nerve have the description of the statement, as for the nerve of every simplicial category. -/
theorem operadicNerve : HASpec.operadicNerve.{u, v} := by
  intro O Mul one comp H Obj Map id mul
  let S : SimplicialColoredOperad O Mul := ⟨one, @comp, H.1, fun n ↦ (H.2 n).1,
    fun n ↦ (H.2 n).2.1, fun n ↦ (H.2 n).2.2⟩
  let E := Operators.enrichedCategory (S := S)
  let C : SmallSimplicialCategory.{max u v} := EnrichedCat.of SSet S.Operators
  exact ⟨E.id_comp, E.comp_id, E.assoc, CoherentNerve.bijective_vertex C,
    CoherentNerve.bijective_edge C, CoherentNerve.injective_triangle C,
    fun _ _ _ ↦ CoherentNerve.mem_range_triangle_iff (C := C),
    CoherentNerve.δ_one_filler (C := C)⟩

end HABook
