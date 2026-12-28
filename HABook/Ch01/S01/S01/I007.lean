module

public import HASpec.Ch01.S01.S01.I007
import HigherAlgebra.Pointed.CofiberChoices

public section

universe u

namespace HABook

open HigherAlgebra.Pointed in
/-- Higher Algebra, Remark 1.1.1.7, with the correction made in the statement. -/
theorem cofiberUniqueness : HASpec.cofiberUniqueness.{u} := fun _ _ hC =>
  ⟨exists_trivialKanFibrations_topEdge hC,
    fun f => ⟨nonempty_fiber_topEdge_iff f, fun h =>
      trivialKanFibrations_fiber_topEdge hC ((nonempty_fiber_topEdge_iff f).1 h)⟩,
    rlp_topEdge_iff hC,
    fun h => ⟨trivialKanFibrations_topEdge hC h, trivialKanFibrations_sections_topEdge hC h⟩⟩

end HABook
