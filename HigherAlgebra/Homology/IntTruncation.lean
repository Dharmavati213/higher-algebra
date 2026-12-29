module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import HigherAlgebra.Homology.IntChainComplex
import HigherAlgebra.Homology.TruncationAdjunction

/-!
# Truncations of chain complexes indexed by the integers

Let `n` be an integer. The inclusion of the chain complexes which vanish below degree `n` has a
right adjoint. For every right adjoint, the counit at a complex `M` is an isomorphism in the
degrees above `n`, and in degree `n` it is a kernel of the differential of `M`. Dually, the
inclusion of the chain complexes which vanish above degree `n` has a left adjoint. The unit is an
isomorphism in the degrees below `n`, and in degree `n` it is a cokernel of the differential.

These are the results on truncations along an embedding of complex shapes, applied to the
embeddings of the natural numbers in the integers. The category of coefficients needs a zero
object and homology, but it need not be abelian.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HigherAlgebra.Homology

variable (C : Type*) [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  [CategoryWithHomology C] (n : ℤ)

/-- The inclusion of the chain complexes which vanish below degree `n` has a right adjoint. -/
theorem isLeftAdjoint_ι_isZero_of_lt :
    (ObjectProperty.ι (fun K : ChainComplex C ℤ => ∀ k < n, IsZero (K.X k))).IsLeftAdjoint := by
  rw [← strictlySupported_embeddingDownIntGE]
  exact (truncLEAdjunction _ C).isLeftAdjoint

/-- The inclusion of the chain complexes which vanish above degree `n` has a left adjoint. -/
theorem isRightAdjoint_ι_isZero_of_gt :
    (ObjectProperty.ι (fun K : ChainComplex C ℤ => ∀ k > n, IsZero (K.X k))).IsRightAdjoint := by
  rw [← strictlySupported_embeddingDownIntLE]
  exact (truncGEAdjunction _ C).isRightAdjoint

variable {C}

/-- For every right adjoint of the inclusion of the chain complexes which vanish below degree
`n`, the counit is an isomorphism above degree `n` and a kernel of the differential in degree
`n`. -/
theorem counit_f_isZero_of_lt
    {τ : ChainComplex C ℤ ⥤
      ObjectProperty.FullSubcategory (fun K : ChainComplex C ℤ => ∀ k < n, IsZero (K.X k))}
    (adj : ObjectProperty.ι _ ⊣ τ) (M : ChainComplex C ℤ) :
    let ε : (τ.obj M).obj ⟶ M := adj.counit.app M
    (∀ k > n, IsIso (ε.f k)) ∧ ∀ m : ℤ, m + 1 = n →
      ∃ w : ε.f n ≫ M.d n m = 0, Nonempty (IsLimit (KernelFork.ofι (ε.f n) w)) := by
  revert τ
  rw [← strictlySupported_embeddingDownIntGE]
  intro τ adj
  refine ⟨fun k hk => ?_, fun m hm => ?_⟩
  · refine (counit_f_of_adjunction (embeddingDownIntGE n) adj M (i := (k - n).toNat) ?_).1 ?_
    · simp; lia
    · rw [boundaryLE_embeddingDownIntGE_iff]
      lia
  · exact (counit_f_of_adjunction (embeddingDownIntGE n) adj M (i := 0) (by simp)).2
      ((boundaryLE_embeddingDownIntGE_iff n 0).2 rfl) m hm

/-- For every left adjoint of the inclusion of the chain complexes which vanish above degree `n`,
the unit is an isomorphism below degree `n` and a cokernel of the differential in degree `n`. -/
theorem unit_f_isZero_of_gt
    {τ : ChainComplex C ℤ ⥤
      ObjectProperty.FullSubcategory (fun K : ChainComplex C ℤ => ∀ k > n, IsZero (K.X k))}
    (adj : τ ⊣ ObjectProperty.ι _) (M : ChainComplex C ℤ) :
    let η : M ⟶ (τ.obj M).obj := adj.unit.app M
    (∀ k < n, IsIso (η.f k)) ∧ ∀ m : ℤ, n + 1 = m →
      ∃ w : M.d m n ≫ η.f n = 0, Nonempty (IsColimit (CokernelCofork.ofπ (η.f n) w)) := by
  revert τ
  rw [← strictlySupported_embeddingDownIntLE]
  intro τ adj
  refine ⟨fun k hk => ?_, fun m hm => ?_⟩
  · refine (unit_f_of_adjunction (embeddingDownIntLE n) adj M (i := (n - k).toNat) ?_).1 ?_
    · simp; lia
    · rw [boundaryGE_embeddingDownIntLE_iff]
      lia
  · exact (unit_f_of_adjunction (embeddingDownIntLE n) adj M (i := 0) (by simp)).2
      ((boundaryGE_embeddingDownIntLE_iff n 0).2 rfl) m hm

end HigherAlgebra.Homology
