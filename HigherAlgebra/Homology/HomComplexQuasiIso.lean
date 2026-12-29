module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Quasi-isomorphisms and cocycles in complexes of morphisms

Let `φ : F ⟶ G` be a quasi-isomorphism of cochain complexes in an abelian category. We compare
cocycles of Mathlib's `CochainComplex.HomComplex` before and after composition with `φ`.

* If `L` is K-injective, then a cocycle from `G` to `L` is a coboundary when its composition with
  `φ` is one. Every cocycle from `F` to `L` is such a composition up to a coboundary.
* If `K` is K-projective, then the same two statements hold for cocycles from `K` to `F` and from
  `K` to `G`.

So composition with `φ` is a quasi-isomorphism of complexes of morphisms in both cases.

The proof uses the mapping cone of `φ`, which is acyclic. Hence every cocycle from the cone to `L`,
or from `K` to the cone, is a coboundary. A cocycle from `G` to `L` with a primitive of its
composition with `φ` gives a cocycle from the cone to `L`, up to signs. A primitive of the latter
gives a primitive of the given cocycle. For the second statement, apply this to the zero cocycle
with a given cocycle from `F` to `L` as primitive. For K-projective `K`, argue in the same way with
cocycles from `K` to `F` and to the cone.
-/

public section

open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex

namespace HigherAlgebra.Homology

variable {A : Type*} [Category* A] [Abelian A]

/-- Every cocycle from a K-projective complex to an acyclic complex is a coboundary. -/
theorem exists_δ_eq_of_isKProjective {K L : CochainComplex A ℤ} {n : ℤ} (z : Cocycle K L n)
    [K.IsKProjective] (hL : L.Acyclic) (m : ℤ) (hm : m + 1 = n) :
    ∃ α : Cochain K L m, δ m n α = z.1 := by
  have hL' : (L⟦n⟧).Acyclic := by
    rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hL ⊢
    exact ObjectProperty.prop_of_iso _
      (((HomotopyCategory.quotient A (.up ℤ)).commShiftIso n).symm.app L)
      ((HomotopyCategory.subcategoryAcyclic A).le_shift n _ hL)
  refine (mem_coboundaries_iff z m hm).1 ((CohomologyClass.toHom_mk_eq_zero_iff z).1 ?_)
  rw [CohomologyClass.toHom_mk]
  exact (HomotopyCategory.eq_of_homotopy _ _ (IsKProjective.homotopyZero _ hL')).trans
    (Functor.map_zero _ _ _)

/-- The mapping cone of a quasi-isomorphism is acyclic. -/
theorem acyclic_mappingCone {F G : CochainComplex A ℤ} (φ : F ⟶ G) [hφ : QuasiIso φ] :
    (mappingCone φ).Acyclic := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  refine (ObjectProperty.trW_iff_of_distinguished _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)).1 ?_
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff φ).2 hφ

variable {F G : CochainComplex A ℤ} (φ : F ⟶ G) [QuasiIso φ] {m n n' : ℤ}

section Precomp

variable {L : CochainComplex A ℤ} [L.IsKInjective]

/-- Let `L` be K-injective and `φ : F ⟶ G` a quasi-isomorphism. A cocycle `x` from `G` to `L` is a
coboundary if its composition with `φ` is one. -/
theorem exists_δ_eq_of_precomp (h : m + 1 = n) (h' : n + 1 = n') (x : Cochain G L n)
    (hx : δ n n' x = 0) (y : Cochain F L m)
    (hy : δ m n y = (Cochain.ofHom φ).comp x (zero_add n)) : ∃ z : Cochain G L m, δ m n z = x := by
  subst h'
  obtain ⟨w, hw⟩ := IsKInjective.eq_δ_of_cocycle (mappingCone.descCocycle φ (n.negOnePow • y)
    (Cocycle.mk x _ rfl hx) h (by simp [hy])) (acyclic_mappingCone φ) m h
  refine ⟨(Cochain.ofHom (mappingCone.inr φ)).comp w (zero_add m), ?_⟩
  rw [δ_ofHom_comp, hw]
  simp

/-- Let `L` be K-injective and `φ : F ⟶ G` a quasi-isomorphism. Every cocycle from `F` to `L` is
the composition of `φ` with a cocycle from `G` to `L`, up to a coboundary. -/
theorem exists_precomp_eq_add_δ (h : m + 1 = n) (h' : n + 1 = n') (y : Cochain F L n)
    (hy : δ n n' y = 0) : ∃ x : Cochain G L n, δ n n' x = 0 ∧ ∃ w : Cochain F L m,
      (Cochain.ofHom φ).comp x (zero_add n) = y + δ m n w := by
  obtain ⟨w, hw⟩ := IsKInjective.eq_δ_of_cocycle (mappingCone.descCocycle φ y
    (0 : Cocycle G L n') h' (by simp [hy])) (acyclic_mappingCone φ) n h'
  have hw' : δ n n' w = mappingCone.descCochain φ y 0 h' := by simpa using hw
  have e := δ_comp (mappingCone.inl φ) w (show -1 + n = m by lia) 0 n' n h (by simp) h'
  rw [hw', mappingCone.inl_descCochain, mappingCone.δ_inl] at e
  refine ⟨-(n.negOnePow • (Cochain.ofHom (mappingCone.inr φ)).comp w (zero_add n)), ?_,
    -((mappingCone.inl φ).comp w (by lia)), ?_⟩
  · rw [δ_neg, δ_units_smul, δ_ofHom_comp, hw']
    simp
  · rw [δ_neg, e]
    simp [Cochain.ofHom_comp]

end Precomp

section Postcomp

variable {K : CochainComplex A ℤ} [K.IsKProjective]

/-- Let `K` be K-projective and `φ : F ⟶ G` a quasi-isomorphism. A cocycle `x` from `K` to `F` is a
coboundary if its composition with `φ` is one. -/
theorem exists_δ_eq_of_postcomp (h : m + 1 = n) (h' : n + 1 = n') (x : Cochain K F n)
    (hx : δ n n' x = 0) (y : Cochain K G m)
    (hy : δ m n y = x.comp (Cochain.ofHom φ) (add_zero n)) : ∃ z : Cochain K F m, δ m n z = x := by
  obtain ⟨w, hw⟩ := exists_δ_eq_of_isKProjective (mappingCone.liftCocycle φ
    (Cocycle.mk x _ h' hx) (-y) h (by simp [hy])) (acyclic_mappingCone φ) (m - 1) (by lia)
  have hw' : δ (m - 1) m w = mappingCone.liftCochain φ x (-y) h := by simpa using hw
  refine ⟨-(w.comp (mappingCone.fst φ).1 (by lia)), ?_⟩
  rw [δ_neg, δ_comp w (mappingCone.fst φ).1 (by lia) m 2 n h (by lia) (by lia), hw']
  simp

/-- Let `K` be K-projective and `φ : F ⟶ G` a quasi-isomorphism. Every cocycle from `K` to `G` is
the composition of a cocycle from `K` to `F` with `φ`, up to a coboundary. -/
theorem exists_postcomp_eq_add_δ (h : m + 1 = n) (h' : n + 1 = n') (y : Cochain K G n)
    (hy : δ n n' y = 0) : ∃ x : Cochain K F n, δ n n' x = 0 ∧ ∃ w : Cochain K G m,
      x.comp (Cochain.ofHom φ) (add_zero n) = y + δ m n w := by
  obtain ⟨w, hw⟩ := exists_δ_eq_of_isKProjective (mappingCone.liftCocycle φ
    (0 : Cocycle K F n') y h' (by simp [hy])) (acyclic_mappingCone φ) m h
  have hw' : δ m n w = mappingCone.liftCochain φ 0 y h' := by simpa using hw
  refine ⟨w.comp (mappingCone.fst φ).1 h, ?_, -(w.comp (mappingCone.snd φ) (add_zero m)), ?_⟩
  · rw [δ_comp w (mappingCone.fst φ).1 h n 2 n' h' h (by lia), hw']
    simp
  · rw [δ_neg, δ_comp w (mappingCone.snd φ) (add_zero m) n 1 n h h (by simp), hw']
    simp

end Postcomp

end HigherAlgebra.Homology
