module

public import HASpec.Ch02.S01.S02.I005
import HigherAlgebra.FactorizationSystems.CocartesianLift

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.1.2.5. For an inner fibration with enough coCartesian lifts of the
left class, a factorization system on the base lifts to one on the source. -/
theorem liftedFactorizationSystem : HASpec.liftedFactorizationSystem.{u} :=
  HigherAlgebra.FactorizationSystems.isFactorizationSystem_of_exists_isCocartesianEdge

end HABook
