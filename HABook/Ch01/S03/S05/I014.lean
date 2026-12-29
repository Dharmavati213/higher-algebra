module

public import HASpec.Ch01.S03.S05.I014
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.MappingComplexQuasiIso

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.Homology
open scoped ZeroObject

universe w v u

namespace HABook

/-- Higher Algebra, Proposition 1.3.5.14. Fibrant complexes are K-injective. So a
quasi-isomorphism induces quasi-isomorphisms of mapping complexes to them, and it is a homotopy
equivalence if both of its ends are fibrant. -/
theorem quasiIsoMapping : HASpec.quasiIsoMapping.{w, v, u} := by
  intro A _ _ _ trivialCofibrations fibrant IsMap M M' f hf
  have rlp {Q : ChainComplex A ℤ} (hQ : fibrant Q) :
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : Q ⟶ 0) := fun X Y i hi =>
    hQ i ⟨fun k => have : Mono i := hi.1; inferInstance, hi.2⟩
  refine ⟨fun Q hQ C C' e e' h h' => ?_, fun hM hM' => exists_homotopyEquiv_of_rlp f (rlp hM)
    (rlp hM')⟩
  have := isKInjective_cochainComplex_of_rlp (rlp hQ)
  exact exists_quasiIso_family_precomp f e e' (fun p x => funext (h p x))
    fun p x => funext (h' p x)

end HABook
