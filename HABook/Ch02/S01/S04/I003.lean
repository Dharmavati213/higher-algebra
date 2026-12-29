module

public import HASpec.Ch02.S01.S04.I003
import HigherAlgebra.MarkedSimplicialSet.RestrictedMarking

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.4.3. The marked simplicial set `B` is `N(Fin∗)` with the inert
morphisms marked. -/
theorem preoperadsSlice : HASpec.preoperadsSlice.{u} := by
  unfold HASpec.preoperadsSlice
  intro _ _ _ B _
  exact ⟨HigherAlgebra.MarkedOver.toOver_isEquivalence B,
    HigherAlgebra.MarkedOver.toOver_obj_bijective B⟩

end HABook
