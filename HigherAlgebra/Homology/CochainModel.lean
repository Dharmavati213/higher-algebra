module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import HigherAlgebra.Homology.AbelianGroupComplex
import HigherAlgebra.Homology.HomComplexQuasiIso

/-!
# Chain complexes that model complexes of morphisms

Let `K` and `L` be cochain complexes. A chain complex `C` of abelian groups models the complex of
morphisms from `K` to `L` when `C.X p` is identified with the group of cochains of degree `-p` and
the differentials correspond to each other. For such models we prove three statements about a
quasi-isomorphism `φ : F ⟶ G` and complexes `K` and `L` in an abelian category.

* If `K` is acyclic and `L` is K-injective, then every model for `K` and `L` is acyclic.
* If `L` is K-injective, then composition with `φ` defines a quasi-isomorphism from every model for
  `G` and `L` to every model for `F` and `L`.
* If `K` is K-projective, then composition with `φ` defines a quasi-isomorphism from every model
  for `K` and `F` to every model for `K` and `G`.
-/

public section

open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex

universe v u

namespace HigherAlgebra.Homology

variable {A : Type u} [Category.{v} A]

/-- The identifications `Φ` of the groups `C.X p` with groups of cochains of degree `-p` commute
with the differentials. -/
@[expose] def IsCochainModel [Preadditive A] {K L : CochainComplex A ℤ}
    {C : ChainComplex AddCommGrpCat.{v} ℤ} (Φ : ∀ p : ℤ, C.X p ≃+ Cochain K L (-p)) : Prop :=
  ∀ (p : ℤ) (x : C.X p), Φ (p - 1) (C.d p (p - 1) x) = δ (-p) (-(p - 1)) (Φ p x)

/-- Additive maps of cochains which commute with the differentials define a map of models. -/
private theorem IsCochainModel.exists_hom [Preadditive A] {K L K' L' : CochainComplex A ℤ}
    {C C' : ChainComplex AddCommGrpCat.{v} ℤ} {Φ : ∀ p : ℤ, C.X p ≃+ Cochain K L (-p)}
    {Φ' : ∀ p : ℤ, C'.X p ≃+ Cochain K' L' (-p)} (h : IsCochainModel Φ) (h' : IsCochainModel Φ')
    (T : ∀ p : ℤ, Cochain K L (-p) →+ Cochain K' L' (-p))
    (hT : ∀ p z, δ (-p) (-(p - 1)) (T p z) = T (p - 1) (δ (-p) (-(p - 1)) z)) :
    ∃ θ : C ⟶ C', ∀ (p : ℤ) (x : C.X p), Φ' p (θ.f p x) = T p (Φ p x) := by
  let t (p : ℤ) : C.X p ⟶ C'.X p := AddCommGrpCat.ofHom
    ((Φ' p).symm.toAddMonoidHom.comp ((T p).comp (Φ p).toAddMonoidHom))
  have ht (p : ℤ) (x : C.X p) : Φ' p (t p x) = T p (Φ p x) := (Φ' p).apply_symm_apply _
  refine ⟨{ f := t, comm' := ?_ }, ht⟩
  rintro i j hij
  obtain rfl : j = i - 1 := by simp at hij; lia
  ext x
  exact (Φ' (i - 1)).injective ((h' i (t i x)).trans ((congrArg _ (ht i x)).trans
    ((hT i _).trans ((congrArg (T (i - 1)) (h i x).symm).trans (ht (i - 1) _).symm))))

variable [Abelian A] {C C' : ChainComplex AddCommGrpCat.{v} ℤ}

/-- A model for the complex of morphisms from an acyclic complex to a K-injective complex is
acyclic. -/
theorem IsCochainModel.acyclic {K L : CochainComplex A ℤ} {Φ : ∀ p : ℤ, C.X p ≃+ Cochain K L (-p)}
    (h : IsCochainModel Φ) (hK : K.Acyclic) [L.IsKInjective] : C.Acyclic := by
  intro q
  obtain ⟨p, rfl⟩ : ∃ p, q = p - 1 := ⟨q + 1, by lia⟩
  refine exactAt_of_forall_exists p (p - 1) (p - 1 - 1) (by simp) (by simp) fun x hx => ?_
  obtain ⟨α, hα⟩ := IsKInjective.eq_δ_of_cocycle (Cocycle.mk (Φ _ x) (-(p - 1 - 1)) (by lia)
    (by rw [← h, hx, map_zero])) hK (-p) (by lia)
  obtain ⟨y, rfl⟩ := (Φ p).surjective α
  exact ⟨y, (Φ (p - 1)).injective ((h p y).trans hα)⟩

variable {F G : CochainComplex A ℤ} (φ : F ⟶ G) [QuasiIso φ]

/-- Composition with a quasi-isomorphism `φ : F ⟶ G` defines a quasi-isomorphism between models for
the complexes of morphisms from `G` and `F` to a K-injective complex. -/
theorem IsCochainModel.exists_quasiIso_precomp {L : CochainComplex A ℤ} [L.IsKInjective]
    {Φ : ∀ p : ℤ, C.X p ≃+ Cochain G L (-p)} {Φ' : ∀ p : ℤ, C'.X p ≃+ Cochain F L (-p)}
    (h : IsCochainModel Φ) (h' : IsCochainModel Φ') :
    ∃ θ : C ⟶ C', (∀ (p : ℤ) (x : C.X p),
      Φ' p (θ.f p x) = (Cochain.ofHom φ).comp (Φ p x) (zero_add _)) ∧ QuasiIso θ := by
  obtain ⟨θ, hθ⟩ := h.exists_hom h' (fun p => AddMonoidHom.mk'
    (fun z => (Cochain.ofHom φ).comp z (zero_add _)) fun a b => Cochain.comp_add _ _ _ _)
    fun p z => δ_ofHom_comp _ _ _
  replace hθ (p : ℤ) (x : C.X p) :
      Φ' p (θ.f p x) = (Cochain.ofHom φ).comp (Φ p x) (zero_add _) := hθ p x
  refine ⟨θ, hθ, (quasiIso_iff θ).2 fun q => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p - 1 := ⟨q + 1, by lia⟩
  refine quasiIsoAt_of_forall_exists θ p (p - 1) (p - 1 - 1) (by simp) (by simp)
    (fun x hx y hy => ?_) (fun y hy => ?_)
  · obtain ⟨z, hz⟩ := exists_δ_eq_of_precomp φ (m := -p) (n' := -(p - 1 - 1)) (by lia) (by lia)
      (Φ _ x) (by rw [← h, hx, map_zero]) (Φ' _ y) (by rw [← h', hy, hθ])
    obtain ⟨z, rfl⟩ := (Φ p).surjective z
    exact ⟨z, (Φ _).injective ((h p z).trans hz)⟩
  · obtain ⟨x, hx, w, hw⟩ := exists_precomp_eq_add_δ φ (m := -p) (n' := -(p - 1 - 1)) (by lia)
      (by lia) (Φ' _ y) (by rw [← h', hy, map_zero])
    obtain ⟨x, rfl⟩ := (Φ _).surjective x
    obtain ⟨w, rfl⟩ := (Φ' _).surjective w
    exact ⟨x, (Φ _).injective (by rw [h, hx, map_zero]), w,
      (Φ' _).injective (by rw [hθ, hw, map_add, h'])⟩

/-- Composition with a quasi-isomorphism `φ : F ⟶ G` defines a quasi-isomorphism between models for
the complexes of morphisms from a K-projective complex to `F` and `G`. -/
theorem IsCochainModel.exists_quasiIso_postcomp {K : CochainComplex A ℤ} [K.IsKProjective]
    {Φ : ∀ p : ℤ, C.X p ≃+ Cochain K F (-p)} {Φ' : ∀ p : ℤ, C'.X p ≃+ Cochain K G (-p)}
    (h : IsCochainModel Φ) (h' : IsCochainModel Φ') :
    ∃ θ : C ⟶ C', (∀ (p : ℤ) (x : C.X p),
      Φ' p (θ.f p x) = (Φ p x).comp (Cochain.ofHom φ) (add_zero _)) ∧ QuasiIso θ := by
  obtain ⟨θ, hθ⟩ := h.exists_hom h' (fun p => AddMonoidHom.mk'
    (fun z => z.comp (Cochain.ofHom φ) (add_zero _)) fun a b => Cochain.add_comp _ _ _ _)
    fun p z => δ_comp_ofHom _ _ _
  replace hθ (p : ℤ) (x : C.X p) :
      Φ' p (θ.f p x) = (Φ p x).comp (Cochain.ofHom φ) (add_zero _) := hθ p x
  refine ⟨θ, hθ, (quasiIso_iff θ).2 fun q => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p - 1 := ⟨q + 1, by lia⟩
  refine quasiIsoAt_of_forall_exists θ p (p - 1) (p - 1 - 1) (by simp) (by simp)
    (fun x hx y hy => ?_) (fun y hy => ?_)
  · obtain ⟨z, hz⟩ := exists_δ_eq_of_postcomp φ (m := -p) (n' := -(p - 1 - 1)) (by lia) (by lia)
      (Φ _ x) (by rw [← h, hx, map_zero]) (Φ' _ y) (by rw [← h', hy, hθ])
    obtain ⟨z, rfl⟩ := (Φ p).surjective z
    exact ⟨z, (Φ _).injective ((h p z).trans hz)⟩
  · obtain ⟨x, hx, w, hw⟩ := exists_postcomp_eq_add_δ φ (m := -p) (n' := -(p - 1 - 1)) (by lia)
      (by lia) (Φ' _ y) (by rw [← h', hy, map_zero])
    obtain ⟨x, rfl⟩ := (Φ _).surjective x
    obtain ⟨w, rfl⟩ := (Φ' _).surjective w
    exact ⟨x, (Φ _).injective (by rw [h, hx, map_zero]), w,
      (Φ' _).injective (by rw [hθ, hw, map_add, h'])⟩

end HigherAlgebra.Homology
