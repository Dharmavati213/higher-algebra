module

public import HASpec.Ch01.S01.S01.I008
import HigherAlgebra.Pointed.CofiberAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation

public section

open HigherAlgebra.Pointed

universe u

namespace HABook

/-- Higher Algebra, Remark 1.1.1.8, for the statement in `HASpec.cofiberLeftAdjoint`: the cofiber
functor is left adjoint to the functor that sends an object to an arrow from a zero object, the unit
is given by cofiber sequences, and the cofiber functor preserves colimits. -/
theorem cofiberLeftAdjoint : HASpec.cofiberLeftAdjoint.{u} := by
  intro C _ hC
  refine ⟨isPointwiseLeftKan_targetVertex_iff_isZero hC, trivialKanFibrations_arrowsFromZero hC,
    fun s G hs hG => ?_⟩
  have adj := isQuasicategoryLeftAdjoint_cofiberFunctor hC hs hG.1 hG.2
  exact ⟨adj, exists_isCofiberUnit hC hs hG.1 hG.2, fun η hη =>
    IsCofiberUnit.isUnit hC hs hG.1 hG.2 hη, fun J q hq => adj.isColimitDiagram_comp q hq⟩

end HABook
