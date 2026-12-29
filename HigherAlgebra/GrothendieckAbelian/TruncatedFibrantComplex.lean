module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import HigherAlgebra.GrothendieckAbelian.FibrantComplex
import HigherAlgebra.Homology.HomotopyLifting
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.UpperTruncation

/-!
# Truncations of complexes with the extension property for acyclic monomorphisms

Let `M` be a chain complex in an abelian category such that `M ⟶ 0` has the right lifting property
for all monomorphisms that are quasi-isomorphisms. For a model structure whose cofibrations are the
monomorphisms and whose weak equivalences are the quasi-isomorphisms this means that `M` is
fibrant. Suppose that the homology of `M` vanishes above degree `n`, and let `t : M ⟶ τ` be the
truncation at `n`. We show that `τ ⟶ 0` has the same lifting property and that `t` is a homotopy
equivalence.

The terms of `M` are injective, so only the term of `τ` in degree `n` needs an argument. Since `M`
is K-injective, there are a chain map `g : τ ⟶ M` and a homotopy from `t ≫ g` to the identity. In
degree `n` they give a map from `τ` to `M` whose composition with `t` is the identity. So the term
of `τ` is a retract of an injective object. A complex of injective objects that vanishes in high
degrees has the lifting property.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.Homology
open scoped ZeroObject

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type*} [Category* A]

/-- Let `t : M ⟶ τ` be a map of chain complexes that is an isomorphism in degree `n - 1` and a
cokernel of the differential in degree `n`. If `t` has a left inverse up to homotopy, then `t.f n`
has a right inverse. -/
private theorem exists_comp_f_eq_id_of_homotopy [Preadditive A] {M τ : ChainComplex A ℤ} (t : M ⟶ τ)
    (n : ℤ) [IsIso (t.f (n - 1))] [Epi (t.f n)] (w : M.d (n + 1) n ≫ t.f n = 0) (g : τ ⟶ M)
    (H : Homotopy (t ≫ g) (𝟙 M)) : ∃ r : τ.X n ⟶ M.X n, r ≫ t.f n = 𝟙 _ := by
  refine ⟨g.f n - τ.d n (n - 1) ≫ inv (t.f (n - 1)) ≫ H.hom (n - 1) n, ?_⟩
  have hH := H.comm n
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n - 1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (n + 1) n by simp),
    HomologicalComplex.comp_f, HomologicalComplex.id_f] at hH
  rw [← cancel_epi (t.f n), Preadditive.sub_comp, Preadditive.comp_sub]
  simp only [Category.assoc]
  rw [t.comm_assoc, reassoc_of% hH]
  simp [w]

variable [Abelian A]

/-- Let `M` be a chain complex such that `M ⟶ 0` has the right lifting property for all
monomorphisms that are quasi-isomorphisms. Let `t : M ⟶ τ` be a quasi-isomorphism that is the
truncation of `M` at `n`. Then the terms of `τ` are injective. -/
theorem injective_X_upperTruncation {M τ : ChainComplex A ℤ} (t : M ⟶ τ) [QuasiIso t] (n : ℤ)
    (hM : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _).rlp (0 : M ⟶ 0))
    (hτ : ∀ k > n, IsZero (τ.X k)) (ht : ∀ k < n, IsIso (t.f k))
    (hn : ∃ w : M.d (n + 1) n ≫ t.f n = 0, Nonempty (IsColimit (CokernelCofork.ofπ (t.f n) w)))
    (k : ℤ) : Injective (τ.X k) := by
  have hi (k : ℤ) : Injective (M.X k) := injective_X_of_rlp hM (j := k - 1) (by simp) (by lia)
  obtain h | rfl | h := lt_trichotomy k n
  · have := ht k h
    exact Injective.of_iso (asIso (t.f k)) (hi k)
  · obtain ⟨w, ⟨hc⟩⟩ := hn
    have : Epi (t.f k) := epi_of_isColimit_cofork hc
    have := ht (k - 1) (by lia)
    have := isKInjective_cochainComplex_of_rlp hM
    obtain ⟨g, ⟨H⟩⟩ := exists_homotopy_comp_of_isKInjective t (𝟙 M)
    obtain ⟨r, hr⟩ := exists_comp_f_eq_id_of_homotopy t k w g H
    exact (Retract.mk r (t.f k) hr).injective
  · exact (hτ k h).injective

/-- Let `M` be a chain complex such that `M ⟶ 0` has the right lifting property for all
monomorphisms that are quasi-isomorphisms, and suppose that the homology of `M` vanishes above
degree `n`. Then the truncation `t : M ⟶ τ` at `n` is a homotopy equivalence, the terms of `τ` are
injective, and `τ ⟶ 0` has the same lifting property. -/
theorem exists_upperTruncation_rlp (M : ChainComplex A ℤ) (n : ℤ)
    (hM : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _).rlp (0 : M ⟶ 0))
    (hn : ∀ k > n, IsZero (M.homology k)) :
    ∃ (τ : ChainComplex A ℤ) (t : M ⟶ τ),
      ((∀ k > n, IsZero (τ.X k)) ∧ (∀ k < n, IsIso (t.f k)) ∧
        ∃ w : M.d (n + 1) n ≫ t.f n = 0,
          Nonempty (IsColimit (CokernelCofork.ofπ (t.f n) w))) ∧
      QuasiIso t ∧ (∀ k : ℤ, Injective (τ.X k)) ∧
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _).rlp (0 : τ ⟶ 0) ∧
      ∃ h : HomotopyEquiv M τ, h.hom = t := by
  obtain ⟨τ, t, h₁, h₂, h₃, h₄⟩ := exists_upperTruncation M n
  have := h₄ hn
  have hi := injective_X_upperTruncation t n hM h₁ h₂ h₃
  have hτ := rlp_of_injective_X hi n h₁
  exact ⟨τ, t, ⟨h₁, h₂, h₃⟩, this, hi, hτ, exists_homotopyEquiv_of_rlp t hM hτ⟩

end HigherAlgebra.GrothendieckAbelian
