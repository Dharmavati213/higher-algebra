module

public import HASpec.AppA.S08.I007
import HigherAlgebra.Recollements.CorrespondenceSections

public section

open HigherAlgebra.Quasicategory HigherAlgebra.Recollements

universe u

namespace HABook

/-- Higher Algebra, Proposition A.8.7, compared with the recollement of the sections of a left exact
Cartesian fibration over the interval. -/
theorem recollementOfCorrespondence : HASpec.recollementOfCorrespondence.{u} := by
  intro M _ p ⟨⟨hA, hD⟩, hp, g, ⟨G, hG, hG₀, hG₁, hGc⟩, hg⟩
  exact ⟨quasicategory_correspondenceSections hp, isRecollement_correspondenceSections hp hA hD
    ⟨⟨G, hG, hG₀, hG₁⟩, hGc⟩ hg (fun _ => Iff.rfl) fun _ => Iff.rfl⟩

end HABook
