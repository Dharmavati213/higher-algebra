module

public import HASpec.Ch01.S01.S01.I003
import HigherAlgebra.Pointed.ZeroMorphism

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 1.1.1.3. -/
theorem zeroMorphism : HASpec.zeroMorphism.{u} := by
  intro C _ z hz x y
  exact ⟨HigherAlgebra.Pointed.isWeaklyContractible_rightMappingSpace_tensor hz x y,
    HigherAlgebra.Pointed.existsUnique_zeroMorphism hz x y⟩

end HABook
