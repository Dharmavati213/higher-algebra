module

public import HASpec.Ch02.S01.S02.I004
import HigherAlgebra.Operad.InertActiveFactorization

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.1.2.4. The inert edges and the active edges of an ∞-operad form a
factorization system. Only the first condition in the definition of an ∞-operad is used. -/
theorem operadFactorizationSystem : HASpec.operadFactorizationSystem.{u} := fun _ _ _ h ↦
  HigherAlgebra.Operad.HasInertLifts.isFactorizationSystem h.1

end HABook
