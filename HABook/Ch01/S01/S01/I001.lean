module

public import HASpec.Ch01.S01.S01.I001
import HigherToposTheory.Chapter7.PointedGroupObjects

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 1.1.1.1, compared with the mapping-space criteria. -/
theorem zeroAndPointed : HASpec.zeroAndPointed.{u} := by
  intro C _
  exact ⟨fun z => HigherToposTheory.isZeroObject_iff_isHInitial_and_isHFinal z,
    exists_congr fun z => HigherToposTheory.isZeroObject_iff_isHInitial_and_isHFinal z⟩

end HABook
