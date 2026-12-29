module

public import HASpec.Ch02.S01.S01.I018
import HigherAlgebra.Operad.Examples

public section

open CategoryTheory Limits

universe u

namespace HABook

/-- Higher Algebra, Example 2.1.1.18. The identity of `N(Fin∗)` is an ∞-operad, and its fiber over
`⟨1⟩` is `Δ[0]`. -/
theorem commutativeOperad : HASpec.commutativeOperad.{u} :=
  ⟨HigherAlgebra.Operad.isInfinityOperad_id, ⟨asIso (pullback.snd _ _)⟩⟩

end HABook
