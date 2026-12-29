module

public import HigherAlgebra.Homology.MappingComplex
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.MappingComplexQuasiIso
import HigherAlgebra.Homology.UpperTruncation
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Exactness of mapping complexes from projective complexes

Let `P` and `Q` be chain complexes indexed by the integers in an abelian category. Suppose that `P`
consists of projective objects and vanishes below degree `n`, and that the homology of `Q` vanishes
above degree `n`. Then the mapping complex of `P` and `Q` is exact in positive degrees. Since `P` is
K-projective, we may replace `Q` by its truncation at `n`. Then the mapping complex vanishes in
positive degrees.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.MappingComplex

universe v u

namespace HigherAlgebra.Homology

variable {A : Type u} [Category.{v} A] [Abelian A] {P Q : ChainComplex A ℤ}
  {C : ChainComplex AddCommGrpCat.{v} ℤ} (e : ∀ p : ℤ, C.X p ≃+ Family P Q p)
  (he : ∀ (p : ℤ) (x : C.X p),
    e (p - 1) (C.d p (p - 1) x) = differential (sub_add_cancel p 1) (e p x))
  (n : ℤ) (hP : ∀ k, Projective (P.X k)) (hP' : ∀ k < n, IsZero (P.X k))
  (hQ : ∀ k > n, IsZero (Q.homology k))

include he hP hP' hQ in
/-- Let `P` be a complex of projective objects that vanishes below degree `n`, and let `Q` have no
homology above degree `n`. Then the mapping complex of `P` and `Q` is exact in positive degrees. -/
theorem exactAt_of_family_of_projective (p : ℤ) (hp : 0 < p) : C.ExactAt p := by
  obtain ⟨R, t, hR, -, -, ht⟩ := exists_upperTruncation Q n
  have := ht hQ
  have := isKProjective_cochainComplex_of_projective hP n hP'
  obtain ⟨θ, -, hθ⟩ := exists_quasiIso_family_postcomp t e
    (fun p => AddEquiv.refl ((mappingComplex P R).X p)) he
    fun p x => mappingComplex_d_apply (sub_add_cancel p 1) x
  rw [exactAt_iff_of_quasiIsoAt θ p]
  have : Subsingleton ((mappingComplex P R).X p) := ⟨fun a b => funext fun k => by
    obtain hk | hk := lt_or_ge k n
    · exact (hP' k hk).eq_of_src _ _
    · exact (hR (k + p) (by lia)).eq_of_tgt _ _⟩
  exact ShortComplex.exact_of_isZero_X₂ _
    (AddCommGrpCat.isZero_of_subsingleton ((mappingComplex P R).X p))

end HigherAlgebra.Homology
