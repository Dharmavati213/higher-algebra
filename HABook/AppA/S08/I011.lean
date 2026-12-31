module

public import HASpec.AppA.S08.I011
import HigherAlgebra.Recollements.CorrespondenceOfRecollement

public section

open HigherAlgebra.Recollements

universe u

namespace HABook

/-- Higher Algebra, Proposition A.8.11, compared with the correspondence of the gluing functor of a
recollement. -/
theorem correspondenceOfRecollement : HASpec.correspondenceOfRecollement.{u} := by
  intro C _ P₀ P₁ h
  obtain ⟨M, hM, p, ψ, ⟨hf, hp, g, ⟨G, hGc⟩, hg⟩, h'⟩ :=
    IsRecollement.exists_categoricalEquivalences_correspondenceSections h
  exact ⟨M, hM, p, ψ, ⟨hf, hp, g, ⟨G.hom, G.over, G.atSource, G.atTarget, hGc⟩, hg⟩, h'⟩

end HABook
