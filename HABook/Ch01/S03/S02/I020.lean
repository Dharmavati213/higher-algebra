module

public import HASpec.Ch01.S03.S02.I020
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.MappingComplexQuasiIso

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.Homology

universe v u

namespace HABook

/-- Higher Algebra, Lemma 1.3.2.20. A bounded below complex of projective objects is K-projective,
so composition with a quasi-isomorphism is a quasi-isomorphism of mapping complexes. -/
theorem projectiveMapping : HASpec.projectiveMapping.{v, u} := by
  intro A _ _ _ P Q Q' g hP ⟨a, ha⟩ hg C C' e e' h h'
  have := isKProjective_cochainComplex_of_projective hP a ha
  exact exists_quasiIso_family_postcomp g e e' (fun p x => funext (h p x))
    fun p x => funext (h' p x)

end HABook
