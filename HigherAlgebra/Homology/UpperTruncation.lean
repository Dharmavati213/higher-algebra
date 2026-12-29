module

public import Mathlib.Algebra.Homology.QuasiIso
import HigherAlgebra.Homology.IntChainComplex
import HigherAlgebra.Homology.TruncationAdjunction
import Mathlib.Algebra.Homology.Embedding.TruncGEHomology

/-!
# The upper truncation of a chain complex

Let `M` be a chain complex indexed by the integers and let `n` be an integer. The truncation of `M`
at `n` is a quotient of `M` which vanishes above degree `n`. It agrees with `M` below degree `n`,
and in degree `n` it is the cokernel of the differential from degree `n + 1`. If the homology of
`M` vanishes above degree `n`, then the projection to the truncation is a quasi-isomorphism.

This is Mathlib's truncation along the embedding `m ↦ n - m` of the natural numbers.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HigherAlgebra.Homology

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  [CategoryWithHomology C]

/-- Every chain complex `M` has a truncation `t : M ⟶ τ` at `n`. The complex `τ` vanishes above
degree `n`, the map `t` is an isomorphism below degree `n`, and in degree `n` it is a cokernel of
the differential. If the homology of `M` vanishes above degree `n`, then `t` is a
quasi-isomorphism. -/
theorem exists_upperTruncation (M : ChainComplex C ℤ) (n : ℤ) :
    ∃ (τ : ChainComplex C ℤ) (t : M ⟶ τ), (∀ k > n, IsZero (τ.X k)) ∧ (∀ k < n, IsIso (t.f k)) ∧
      (∃ w : M.d (n + 1) n ≫ t.f n = 0, Nonempty (IsColimit (CokernelCofork.ofπ (t.f n) w))) ∧
      ((∀ k > n, IsZero (M.homology k)) → QuasiIso t) := by
  refine ⟨M.truncGE (embeddingDownIntLE n), M.πTruncGE (embeddingDownIntLE n), ?_, fun k hk => ?_,
    ?_, fun h => ?_⟩
  · have h : strictlySupported (embeddingDownIntLE n) C (M.truncGE (embeddingDownIntLE n)) :=
      inferInstance
    rwa [strictlySupported_embeddingDownIntLE] at h
  · refine isIso_πTruncGE_f _ M (i := (n - k).toNat) (by simp; lia) ?_
    rw [boundaryGE_embeddingDownIntLE_iff]
    lia
  · exact nonempty_isColimit_πTruncGE_f _ M (i := 0) (by simp)
      ((boundaryGE_embeddingDownIntLE_iff n 0).2 rfl) (by simp)
  · rw [HomologicalComplex.quasiIso_πTruncGE_iff_isSupported]
    refine ⟨fun k hk => ?_⟩
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    refine h k (not_le.1 fun hkn => hk (n - k).toNat ?_)
    simp
    lia

end HigherAlgebra.Homology
