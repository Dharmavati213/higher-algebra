module

public import HASpec.Ch01.S03.S05.I012
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.MappingComplexQuasiIso

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.Homology

universe w v u

namespace HABook

/-- Higher Algebra, Lemma 1.3.5.12. A fibrant complex is K-injective, so composition with a
quasi-isomorphism is a quasi-isomorphism of mapping complexes. -/
theorem trivialCofibrationMapping : HASpec.trivialCofibrationMapping.{w, v, u} := by
  intro A _ _ _ trivialCofibrations fibrant IsMap M' M f hf Q hQ C C' e e' h h'
  have := isKInjective_cochainComplex_of_rlp (Q := Q) fun X Y i hi =>
    hQ i ⟨fun k => have : Mono i := hi.1; inferInstance, hi.2⟩
  have : QuasiIso f := hf.2
  exact exists_quasiIso_family_precomp f e e' (fun p x => funext (h p x))
    fun p x => funext (h' p x)

end HABook
