module

public import HigherAlgebra.Homology.MappingComplex
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import HigherAlgebra.Homology.CochainModel
import HigherAlgebra.Homology.CochainRegrading

/-!
# Mapping complexes and quasi-isomorphisms

Let `C` be a chain complex of abelian groups whose groups are identified with the families of
morphisms between two chain complexes `M` and `N`, compatibly with the differentials. By regrading,
`C` models the complex of morphisms between the attached cochain complexes. So the results on such
models give the following statements.

* `C` is acyclic if `M` is acyclic and `N` is K-injective after regrading.
* Composition with a quasi-isomorphism `M' ⟶ M` is a quasi-isomorphism of mapping complexes if the
  target `N` is K-injective after regrading.
* Composition with a quasi-isomorphism `N ⟶ N'` is a quasi-isomorphism of mapping complexes if the
  source `M` is K-projective after regrading.
-/

public section

open CategoryTheory CochainComplex CochainComplex.HomComplex HigherAlgebra.MappingComplex

universe v u

namespace HigherAlgebra.Homology

variable {A : Type u} [Category.{v} A]

section Preadditive

variable [Preadditive A] {M N : ChainComplex A ℤ} {C : ChainComplex AddCommGrpCat.{v} ℤ}

/-- The elements of degree `p` as cochains of degree `-p`. -/
private noncomputable def cochainEquiv (e : ∀ p : ℤ, C.X p ≃+ Family M N p) (p : ℤ) :
    C.X p ≃+ Cochain (regrade M) (regrade N) (-p) :=
  (e p).trans (AddEquiv.ofBijective (toCochain (add_neg_cancel p)) (toCochain_bijective _))

private theorem isCochainModel_cochainEquiv {e : ∀ p : ℤ, C.X p ≃+ Family M N p}
    (he : ∀ (p : ℤ) (x : C.X p),
      e (p - 1) (C.d p (p - 1) x) = differential (sub_add_cancel p 1) (e p x)) :
    IsCochainModel (cochainEquiv e) := fun p x =>
  (congrArg (toCochain (add_neg_cancel (p - 1))) (he p x)).trans
    (δ_toCochain (add_neg_cancel p) (add_neg_cancel (p - 1)) (sub_add_cancel p 1) (e p x)).symm

private theorem toCochain_precomp {M' : ChainComplex A ℤ} (f : M' ⟶ M) {p : ℤ}
    (g : Family M N p) :
    toCochain (add_neg_cancel p) (fun n => f.f n ≫ g n : Family M' N p) =
      (Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map f)).comp
        (toCochain (add_neg_cancel p) g) (zero_add _) := by
  ext i j hij
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
  exact Category.assoc _ _ _

private theorem toCochain_postcomp {N' : ChainComplex A ℤ} (f : N ⟶ N') {p : ℤ}
    (g : Family M N p) :
    toCochain (add_neg_cancel p) (fun n => g n ≫ f.f (n + p) : Family M N' p) =
      (toCochain (add_neg_cancel p) g).comp
        (Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map f))
          (add_zero _) := by
  ext i j hij
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  change entry (fun n => g n ≫ f.f (n + p) : Family M N' p) (-i) (-j) _ =
    entry g (-i) (-j) _ ≫ f.f (-j)
  simp [entry, HomologicalComplex.XIsoOfEq_hom_naturality]

end Preadditive

variable [Abelian A] {M M' N N' : ChainComplex A ℤ} {C C' : ChainComplex AddCommGrpCat.{v} ℤ}

/-- The mapping complex of an acyclic chain complex and a chain complex that is K-injective after
regrading is acyclic. -/
theorem acyclic_of_family (e : ∀ p : ℤ, C.X p ≃+ Family M N p)
    (he : ∀ (p : ℤ) (x : C.X p),
      e (p - 1) (C.d p (p - 1) x) = differential (sub_add_cancel p 1) (e p x))
    (hM : M.Acyclic) [(regrade N).IsKInjective] : C.Acyclic :=
  (isCochainModel_cochainEquiv he).acyclic (acyclic_cochainComplex hM)

/-- Composition with a quasi-isomorphism `f : M' ⟶ M` defines a quasi-isomorphism from the mapping
complex of `M` and `N` to the one of `M'` and `N`, if `N` is K-injective after regrading. -/
theorem exists_quasiIso_family_precomp (f : M' ⟶ M) [QuasiIso f] [(regrade N).IsKInjective]
    (e : ∀ p : ℤ, C.X p ≃+ Family M N p) (e' : ∀ p : ℤ, C'.X p ≃+ Family M' N p)
    (he : ∀ (p : ℤ) (x : C.X p),
      e (p - 1) (C.d p (p - 1) x) = differential (sub_add_cancel p 1) (e p x))
    (he' : ∀ (p : ℤ) (x : C'.X p),
      e' (p - 1) (C'.d p (p - 1) x) = differential (sub_add_cancel p 1) (e' p x)) :
    ∃ θ : C ⟶ C', (∀ (p : ℤ) (x : C.X p) (n : ℤ), e' p (θ.f p x) n = f.f n ≫ e p x n) ∧
      QuasiIso θ := by
  obtain ⟨θ, hθ, h⟩ := (isCochainModel_cochainEquiv he).exists_quasiIso_precomp
    ((ChainComplex.cochainComplexEquivalence A).functor.map f) (isCochainModel_cochainEquiv he')
  exact ⟨θ, fun p x n => congrFun ((toCochain_bijective (add_neg_cancel p)).1
    ((hθ p x).trans (toCochain_precomp f (e p x)).symm)) n, h⟩

/-- Composition with a quasi-isomorphism `f : N ⟶ N'` defines a quasi-isomorphism from the mapping
complex of `M` and `N` to the one of `M` and `N'`, if `M` is K-projective after regrading. -/
theorem exists_quasiIso_family_postcomp (f : N ⟶ N') [QuasiIso f] [(regrade M).IsKProjective]
    (e : ∀ p : ℤ, C.X p ≃+ Family M N p) (e' : ∀ p : ℤ, C'.X p ≃+ Family M N' p)
    (he : ∀ (p : ℤ) (x : C.X p),
      e (p - 1) (C.d p (p - 1) x) = differential (sub_add_cancel p 1) (e p x))
    (he' : ∀ (p : ℤ) (x : C'.X p),
      e' (p - 1) (C'.d p (p - 1) x) = differential (sub_add_cancel p 1) (e' p x)) :
    ∃ θ : C ⟶ C', (∀ (p : ℤ) (x : C.X p) (n : ℤ), e' p (θ.f p x) n = e p x n ≫ f.f (n + p)) ∧
      QuasiIso θ := by
  obtain ⟨θ, hθ, h⟩ := (isCochainModel_cochainEquiv he).exists_quasiIso_postcomp
    ((ChainComplex.cochainComplexEquivalence A).functor.map f) (isCochainModel_cochainEquiv he')
  exact ⟨θ, fun p x n => congrFun ((toCochain_bijective (add_neg_cancel p)).1
    ((hθ p x).trans (toCochain_postcomp f (e p x)).symm)) n, h⟩

end HigherAlgebra.Homology
