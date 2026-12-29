module

public import HASpec.Ch01.S02.S03.I005
import HigherAlgebra.DoldKan.SumFormula

public section

open HigherAlgebra.DoldKan

universe v u

namespace HABook

/-- Higher Algebra, Construction 1.2.3.5. The functors with the printed description are those
isomorphic to Mathlib's `Γ₀`. -/
theorem doldKanConstruction : HASpec.doldKanConstruction.{v, u} := by
  intro A _ _ _ DK
  refine Iff.trans ⟨?_, ?_⟩ (SumFormula.nonempty_iff DK)
  · rintro ⟨ι, π, h₁, h₂, h₃, h₄⟩
    exact ⟨⟨ι, π, fun K n => (h₁ K n).some, h₂, h₃, h₄⟩⟩
  · rintro ⟨s⟩
    exact ⟨s.ι, s.π, fun K n => ⟨s.isColimit K n⟩, s.ι_π, s.ι_map_π, s.ι_naturality⟩

end HABook
