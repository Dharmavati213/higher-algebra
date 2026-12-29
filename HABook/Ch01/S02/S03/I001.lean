module

public import HASpec.Ch01.S02.S03.I001
import HigherAlgebra.Homology.IntChainComplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits

public section

open CategoryTheory.Limits HigherAlgebra.Homology

universe v u

namespace HABook

/-- Higher Algebra, Definition 1.2.3.1, compared with Mathlib's `ChainComplex A ℤ`. The
equivalences with complexes indexed by the natural numbers are restrictions along embeddings of
complex shapes. -/
theorem chainComplexes : HASpec.chainComplexes.{v, u} := by
  intro A _ _ _
  have : HasZeroObject A := hasZeroObject_of_hasFiniteBiproducts A
  have : HasFiniteProducts (ChainComplex A ℤ) := ⟨fun _ => inferInstance⟩
  refine ⟨chainComplex_bijective_components A, chainComplexHom_bijective_components,
    fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, HasFiniteBiproducts.of_hasFiniteProducts, fun n =>
      ⟨⟨embeddingDownIntGE n, inferInstance, fun _ => rfl, ?_⟩,
        ⟨embeddingDownIntLE n, inferInstance, fun _ => rfl, ?_⟩⟩⟩
  · rw [← strictlySupported_embeddingDownIntGE]
    exact isEquivalence_restrictionFunctor _ A
  · rw [← strictlySupported_embeddingDownIntLE]
    exact isEquivalence_restrictionFunctor _ A

end HABook
