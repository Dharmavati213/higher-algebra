module

public import HASpec.Ch07.S03.S01.I010
import HigherAlgebra.FiniteSpaces.ZeroSphereArrow
import HigherAlgebra.Presentable.ExcisiveTangentBundle

public section

open CategoryTheory

universe u

namespace HABook

/-- Higher Algebra, Proposition 7.3.1.10. Let `C` be a presentable ∞-category. The functor from
`Exc(S_*^fin, C)` to `Fun(Δ[1], C)` that carries an excisive functor `X` to `X(S⁰) ⟶ X(*)`
exhibits `Exc(S_*^fin, C)` as a tangent bundle to `C`. -/
theorem excisiveTangentBundle : HASpec.excisiveTangentBundle.{u} := by
  refine ⟨HigherAlgebra.FiniteSpaces.exists_zeroSphere_arrow, ?_⟩
  rintro C _ hC α ⟨⟨σ, hσ, h00, h10, h01, hs⟩, hz⟩
  exact HigherAlgebra.Presentable.isStableEnvelopeOfFibration_excisiveFunctors hC hσ h00 h10 h01
    hs hz

end HABook
