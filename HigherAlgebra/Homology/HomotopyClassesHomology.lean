module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import HigherAlgebra.Homology.HomotopyLifting
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.UpperTruncation
import Mathlib.Algebra.Homology.Single

/-!
# Homotopy classes of chain maps and maps on one homology object

Let `P` and `Q` be chain complexes indexed by the integers in an abelian category. Suppose that `P`
consists of projective objects and vanishes below degree `n`, and that the homology of `Q` vanishes
above degree `n`. Then the homology in degree `n` gives an isomorphism from the group of homotopy
classes of chain maps from `P` to `Q` to the group of maps from `H_n(P)` to `H_n(Q)`.

If `Q` itself vanishes above degree `n`, then this holds already for chain maps, and `P` does not
have to be projective. In that case `H_n(P)` is a quotient of `P.X n` and `H_n(Q)` is a subobject
of `Q.X n`. In general, the truncation of `Q` at `n` is a complex of this kind and the projection
to it is a quasi-isomorphism. Since `P` is K-projective, chain maps from `P` lift along the
projection, uniquely up to homotopy.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherAlgebra.Homology

variable {A : Type*} [Category* A]

section Strict

variable [HasZeroMorphisms A] [CategoryWithHomology A] {P R : ChainComplex A ℤ} (n : ℤ)
  (hP : ∀ k < n, IsZero (P.X k)) (hR : ∀ k > n, IsZero (R.X k))

include hP hR

/-- Let `P` vanish below degree `n` and let `R` vanish above degree `n`. A chain map from `P` to
`R` is zero if it is zero on homology in degree `n`. -/
theorem eq_zero_of_homologyMap_eq_zero (f : P ⟶ R) (hf : homologyMap f n = 0) : f = 0 := by
  ext k
  obtain h | rfl | h := lt_trichotomy k n
  · exact (hP k h).eq_of_src _ _
  · have := P.isIso_iCycles k (k - 1) (by simp) ((hP (k - 1) (by lia)).eq_of_tgt _ _)
    have := R.isIso_homologyπ (k + 1) k (by simp) ((hR (k + 1) (by lia)).eq_of_src _ _)
    have h₁ : cyclesMap f k = 0 := by
      rw [← cancel_mono (R.homologyπ k), ← homologyπ_naturality, hf, comp_zero, zero_comp]
    rw [← cancel_epi (P.iCycles k), ← cyclesMap_i, h₁, zero_comp, zero_f, comp_zero]
  · exact (hR k h).eq_of_tgt _ _

/-- Let `P` vanish below degree `n` and let `R` vanish above degree `n`. Every map on homology in
degree `n` comes from a chain map. -/
theorem exists_homologyMap_eq [HasZeroObject A] (γ : P.homology n ⟶ R.homology n) :
    ∃ f : P ⟶ R, homologyMap f n = γ := by
  have := P.isIso_iCycles n (n - 1) (by simp) ((hP (n - 1) (by lia)).eq_of_tgt _ _)
  have := R.isIso_homologyπ (n + 1) n (by simp) ((hR (n + 1) (by lia)).eq_of_src _ _)
  let a : P ⟶ (single A (ComplexShape.down ℤ) n).obj (P.homology n) :=
    mkHomToSingle (inv (P.iCycles n) ≫ P.homologyπ n) fun i _ => by
      have : P.d i n ≫ inv (P.iCycles n) = P.toCycles i n := by
        rw [IsIso.comp_inv_eq, P.toCycles_i]
      rw [reassoc_of% this, P.toCycles_comp_homologyπ]
  let b : (single A (ComplexShape.down ℤ) n).obj (P.homology n) ⟶ R :=
    mkHomFromSingle (γ ≫ inv (R.homologyπ n) ≫ R.iCycles n) fun i _ => by simp
  refine ⟨a ≫ b, ?_⟩
  have h : cyclesMap (a ≫ b) n = P.homologyπ n ≫ γ ≫ inv (R.homologyπ n) := by
    rw [← cancel_mono (R.iCycles n), cyclesMap_i]
    simp [a, b]
  rw [← cancel_epi (P.homologyπ n), homologyπ_naturality, h]
  simp

end Strict

variable [Abelian A] {P Q : ChainComplex A ℤ} (n : ℤ) (hP : ∀ k, Projective (P.X k))
  (hP' : ∀ k < n, IsZero (P.X k)) (hQ : ∀ k > n, IsZero (Q.homology k))

include hP hP' hQ

/-- Let `P` be a complex of projective objects that vanishes below degree `n`, and let `Q` have no
homology above degree `n`. A chain map from `P` to `Q` is homotopic to zero exactly when it is zero
on homology in degree `n`. -/
theorem nonempty_homotopy_zero_iff_homologyMap_eq_zero (f : P ⟶ Q) :
    Nonempty (Homotopy f 0) ↔ homologyMap f n = 0 := by
  refine ⟨fun ⟨H⟩ => (H.homologyMap_eq n).trans (homologyMap_zero _ _ _), fun hf => ?_⟩
  obtain ⟨R, t, hR, -, -, ht⟩ := exists_upperTruncation Q n
  have := ht hQ
  have := isKProjective_cochainComplex_of_projective hP n hP'
  exact nonempty_homotopy_zero_of_comp t f (Homotopy.ofEq
    (eq_zero_of_homologyMap_eq_zero n hP' hR _ (by rw [homologyMap_comp, hf, zero_comp])))

/-- Let `P` be a complex of projective objects that vanishes below degree `n`, and let `Q` have no
homology above degree `n`. Every map on homology in degree `n` comes from a chain map. -/
theorem exists_homologyMap_eq_of_projective (γ : P.homology n ⟶ Q.homology n) :
    ∃ f : P ⟶ Q, homologyMap f n = γ := by
  obtain ⟨R, t, hR, -, -, ht⟩ := exists_upperTruncation Q n
  have := ht hQ
  have := isKProjective_cochainComplex_of_projective hP n hP'
  obtain ⟨g, hg⟩ := exists_homologyMap_eq n hP' hR (γ ≫ homologyMap t n)
  obtain ⟨f, ⟨H⟩⟩ := exists_homotopy_comp_of_isKProjective t g
  refine ⟨f, ?_⟩
  rw [← cancel_mono (homologyMap t n), ← homologyMap_comp, H.homologyMap_eq n, hg]

/-- Let `P` be a complex of projective objects that vanishes below degree `n`, and let `Q` have no
homology above degree `n`. The group of homotopy classes of chain maps from `P` to `Q` is the group
of maps on homology in degree `n`. -/
theorem exists_homotopyClasses_addEquiv_homology :
    ∃ φ : ((HomotopyCategory.quotient A (ComplexShape.down ℤ)).obj P ⟶
        (HomotopyCategory.quotient A (ComplexShape.down ℤ)).obj Q) ≃+
          (P.homology n ⟶ Q.homology n),
      ∀ f : P ⟶ Q, φ ((HomotopyCategory.quotient A _).map f) = homologyMap f n := by
  let q := HomotopyCategory.quotient A (ComplexShape.down ℤ)
  let F := HomotopyCategory.homologyFunctor A (ComplexShape.down ℤ) n
  let ι := HomotopyCategory.homologyFunctorFactors A (ComplexShape.down ℤ) n
  let φ : (q.obj P ⟶ q.obj Q) →+ (P.homology n ⟶ Q.homology n) :=
    AddMonoidHom.mk' (fun a => ι.inv.app P ≫ F.map a ≫ ι.hom.app Q) fun a b => by
      simp [F.map_add]
  have hφ (f : P ⟶ Q) : φ (q.map f) = homologyMap f n :=
    (congrArg (ι.inv.app P ≫ ·) (ι.hom.naturality f)).trans (Iso.inv_hom_id_app_assoc ι P _)
  refine ⟨AddEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun a ha => ?_, fun γ => ?_⟩, hφ⟩
  · obtain ⟨f, rfl⟩ := q.map_surjective a
    rw [HomotopyCategory.quotient_map_eq_zero_iff,
      nonempty_homotopy_zero_iff_homologyMap_eq_zero n hP hP' hQ, ← hφ, ha]
  · obtain ⟨f, hf⟩ := exists_homologyMap_eq_of_projective n hP hP' hQ γ
    exact ⟨q.map f, (hφ f).trans hf⟩

end HigherAlgebra.Homology
