module

public import HASpec.Ch02.S01.S01.I010
import HigherAlgebra.Operad.InfinityOperad

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 2.1.1.10. Condition (2) in the definition of an ∞-operad does not
depend on the choice of the coCartesian lifts, and condition (1) gives transport between the fibers
along inert morphisms. -/
theorem infinityOperad : HASpec.infinityOperad.{u} := fun _ _ _ ↦
  ⟨HigherAlgebra.Operad.isInfinityOperad_iff, fun h _ _ f hf ↦
    HigherAlgebra.Operad.HasInertLifts.exists_fiber_transport h f hf⟩

end HABook
