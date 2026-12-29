module

public import HASpec.Ch01.S03.S05.I011
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.MappingComplexQuasiIso

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.Homology

universe w v u

namespace HABook

/-- Higher Algebra, Lemma 1.3.5.11. A fibrant complex is K-injective, and mapping complexes from
acyclic complexes to K-injective complexes are acyclic. -/
theorem acyclicMappingComplex : HASpec.acyclicMappingComplex.{w, v, u} := by
  intro A _ _ _ trivialCofibrations fibrant IsMap M Q hM hQ C e h
  have := isKInjective_cochainComplex_of_rlp (Q := Q) fun X Y i hi =>
    hQ i ⟨fun k => have : Mono i := hi.1; inferInstance, hi.2⟩
  exact acyclic_of_family e (fun p x => funext (h p x)) hM

end HABook
