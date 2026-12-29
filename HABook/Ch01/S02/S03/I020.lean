module

public import HASpec.Ch01.S02.S03.I020
import HigherAlgebra.Additive.MultiAdditive

public section

open HigherAlgebra.MultiAdditive

universe w v v' u u'

namespace HABook

/-- Higher Algebra, Remark 1.2.3.20. The action of a multi-additive functor on morphisms is
multilinear, so it factors through the tensor product. -/
theorem multiAdditiveHom : HASpec.multiAdditiveHom.{w, v, v', u, u'} := by
  intro n A _ _ _ B _ _ _ F hF X X'
  have h : IsMultiAdditive F := (isMultiAdditive_iff_preservesFiniteCoproducts F).2 hF
  obtain ⟨μ, hμ⟩ := (isMultiAdditive_iff_exists_multilinearMap F).1 h X X'
  exact ⟨h X X', fun T _ t hT => by simpa only [hμ] using hT _ μ⟩

end HABook
