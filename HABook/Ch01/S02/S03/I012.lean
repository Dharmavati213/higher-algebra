module

public import HASpec.Ch01.S02.S03.I012
import HigherAlgebra.DoldKan.MooreComplex

public section

open HigherAlgebra.DoldKan

universe v u

namespace HABook

/-- Higher Algebra, Lemma 1.2.3.12. The normalized Moore complex is right adjoint to the Dold–Kan
construction, and the unit is an isomorphism. -/
theorem normalizedAdjunction : HASpec.normalizedAdjunction.{v, u} := by
  intro A _ _
  exact ⟨normalizedMooreComplexΓ₀Iso A, normalizedMooreComplexΓ₀Iso_hom_app_f_arrow A,
    Γ₀NormalizedMooreComplexAdjunction A, Γ₀NormalizedMooreComplexAdjunction_unit A⟩

end HABook
