module

public import HASpec.Ch01.S02.S03.I019
import HigherAlgebra.Additive.MultiAdditive

public section

open HigherAlgebra.MultiAdditive

universe v v' u u'

namespace HABook

/-- Higher Algebra, Definition 1.2.3.19. The conditions on the functors of one variable are
equivalent to additivity of the functor in each variable. -/
theorem multiAdditive : HASpec.multiAdditive.{v, v', u, u'} := by
  intro n A _ _ _ B _ _ _ F G
  refine ⟨fun i X a => congrArg F.obj (insertFunctor_obj i X a), ?_⟩
  tfae_have 2 ↔ 1 :=
    forall₂_congr fun i X => preservesFiniteCoproducts_iff_isColimit_cofan (G i X)
  tfae_have 4 ↔ 2 := isMultiAdditive_iff_preservesFiniteCoproducts F
  tfae_have 4 ↔ 3 := isMultiAdditive_iff_additive F
  tfae_finish

end HABook
