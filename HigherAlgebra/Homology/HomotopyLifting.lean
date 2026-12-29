module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import HigherAlgebra.Homology.CochainRegrading
import HigherAlgebra.Homology.HomComplexQuasiIso
import HigherToposTheory.Chapter4.ChainComplexMappingGroups

/-!
# Lifting chain maps along quasi-isomorphisms

Let `t : Q ⟶ R` be a quasi-isomorphism of chain complexes indexed by the integers. If the chain
complex `P` is K-projective after regrading, then every chain map from `P` to `R` factors through
`t` up to homotopy, and a chain map from `P` to `Q` is homotopic to zero if its composition with `t`
is. If `P` is K-injective after regrading, then every chain map from `Q` to `P` extends along `t` up
to homotopy.

The proofs use Mathlib's cochains between cochain complexes. A homotopy is a cochain of degree
`-1`, and a chain map is a cocycle of degree `0`.
-/

public section

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace HigherAlgebra.Homology

variable {A : Type*} [Category* A]

section Preadditive

variable [Preadditive A] {M N : ChainComplex A ℤ}

/-- Two chain maps are homotopic exactly when the attached cocycles of degree zero differ by a
coboundary. -/
theorem nonempty_homotopy_iff_exists_cochain (f g : M ⟶ N) :
    Nonempty (Homotopy f g) ↔
      ∃ z : Cochain ((ChainComplex.cochainComplexEquivalence A).functor.obj M)
          ((ChainComplex.cochainComplexEquivalence A).functor.obj N) (-1),
        Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map f) =
          δ (-1) 0 z +
            Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map g) :=
  ((HigherToposTheory.ChainComplexMappingGroups.negToCochainHomotopyEquiv f g).trans
    (Cochain.equivHomotopy _ _)).nonempty_congr.trans nonempty_subtype

/-- Every cocycle of degree zero between the attached cochain complexes comes from a chain map. -/
theorem exists_ofHom_eq_of_δ_eq_zero
    (x : Cochain ((ChainComplex.cochainComplexEquivalence A).functor.obj M)
      ((ChainComplex.cochainComplexEquivalence A).functor.obj N) 0) (hx : δ 0 1 x = 0) :
    ∃ f : M ⟶ N,
      Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map f) = x := by
  obtain ⟨f, hf⟩ := (ChainComplex.cochainComplexEquivalence A).functor.map_surjective
    (Cocycle.homOf (Cocycle.mk x 1 (by simp) hx))
  exact ⟨f, by simp [hf]⟩

end Preadditive

variable [Abelian A] {P Q R : ChainComplex A ℤ} (t : Q ⟶ R) [QuasiIso t]

section Projective

variable [((ChainComplex.cochainComplexEquivalence A).functor.obj P).IsKProjective]

/-- Let `P` be K-projective after regrading. Every chain map from `P` to the target of a
quasi-isomorphism `t` factors through `t` up to homotopy. -/
theorem exists_homotopy_comp_of_isKProjective (g : P ⟶ R) :
    ∃ f : P ⟶ Q, Nonempty (Homotopy (f ≫ t) g) := by
  obtain ⟨x, hx, w, hw⟩ := exists_postcomp_eq_add_δ
    ((ChainComplex.cochainComplexEquivalence A).functor.map t) (m := -1) (n := 0) (n' := 1)
    (by simp) (by simp)
    (Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map g)) (by simp)
  obtain ⟨f, rfl⟩ := exists_ofHom_eq_of_δ_eq_zero x hx
  exact ⟨f, (nonempty_homotopy_iff_exists_cochain _ _).2
    ⟨w, by rw [Functor.map_comp, Cochain.ofHom_comp, hw, add_comm]⟩⟩

/-- Let `P` be K-projective after regrading. A chain map from `P` to the source of a
quasi-isomorphism `t` is homotopic to zero if its composition with `t` is. -/
theorem nonempty_homotopy_zero_of_comp (f : P ⟶ Q) (h : Homotopy (f ≫ t) 0) :
    Nonempty (Homotopy f 0) := by
  obtain ⟨y, hy⟩ := (nonempty_homotopy_iff_exists_cochain _ _).1 ⟨h⟩
  obtain ⟨z, hz⟩ := exists_δ_eq_of_postcomp
    ((ChainComplex.cochainComplexEquivalence A).functor.map t) (m := -1) (n := 0) (n' := 1)
    (by simp) (by simp)
    (Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map f)) (by simp) y
    (by simpa [Cochain.ofHom_comp] using hy.symm)
  exact (nonempty_homotopy_iff_exists_cochain _ _).2 ⟨z, by simp [hz]⟩

end Projective

/-- Let `P` be K-injective after regrading. Every chain map to `P` from the source of a
quasi-isomorphism `t` extends along `t` up to homotopy. -/
theorem exists_homotopy_comp_of_isKInjective
    [((ChainComplex.cochainComplexEquivalence A).functor.obj P).IsKInjective] (f : Q ⟶ P) :
    ∃ g : R ⟶ P, Nonempty (Homotopy (t ≫ g) f) := by
  obtain ⟨x, hx, w, hw⟩ := exists_precomp_eq_add_δ
    ((ChainComplex.cochainComplexEquivalence A).functor.map t) (m := -1) (n := 0) (n' := 1)
    (by simp) (by simp)
    (Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map f)) (by simp)
  obtain ⟨g, rfl⟩ := exists_ofHom_eq_of_δ_eq_zero x hx
  exact ⟨g, (nonempty_homotopy_iff_exists_cochain _ _).2
    ⟨w, by rw [Functor.map_comp, Cochain.ofHom_comp, hw, add_comm]⟩⟩

end HigherAlgebra.Homology
