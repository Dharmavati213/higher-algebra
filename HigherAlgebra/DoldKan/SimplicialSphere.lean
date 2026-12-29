module

public import HigherAlgebra.SimplicialAbelian.Free
public import HigherToposTheory.Chapter4.ChainComplexMappingComposition
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# The Dold–Kan construction of a complex concentrated in one degree

Let `S` be a chain complex of abelian groups with `S.X n` isomorphic to `ℤ` and all other terms
zero. The Dold–Kan construction `Γ₀` sends `S` to the quotient of the free simplicial abelian group
on `Δ[n]` by the one on its boundary.

Both sides are free in degree `m` on the surjections `⦋m⦌ ⟶ ⦋n⦌`. For the quotient this holds
because the other maps `⦋m⦌ ⟶ ⦋n⦌` are the simplices of the boundary. For `Γ₀.obj S` only the
summands of these surjections are nonzero. The map from the free simplicial abelian group on
`Δ[n]` to `Γ₀.obj S` that is given by a generator of `S.X n` identifies the two.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology.DoldKan
open CategoryTheory.SimplicialObject HigherAlgebra.SimplicialAbelian
open HigherToposTheory.ChainComplexMappingComposition
open scoped Simplicial

universe u

namespace HigherAlgebra.DoldKan

/-- The map from the free simplicial abelian group on `∂Δ[n]` to the one on `Δ[n]`. -/
abbrev freeBoundaryMap (n : ℕ) :
    free.{u}.obj (∂Δ[n] : SSet.{u}) ⟶ freeStdSimplex n :=
  free.map (SSet.boundary n).ι

/-- The free simplicial abelian group on `∂Δ[n]` is a subobject of the one on `Δ[n]`. -/
instance (n : ℕ) : Mono (freeBoundaryMap.{u} n) :=
  have (Δ : SimplexCategoryᵒᵖ) : Mono ((freeBoundaryMap.{u} n).app Δ) :=
    inferInstanceAs (Mono (AddCommGrpCat.free.map ((SSet.boundary n).ι.app Δ)))
  NatTrans.mono_of_mono_app _

variable {n : ℕ} {S : ChainComplex AddCommGrpCat.{u} ℕ}

/-- The inclusion of the summand of a surjection. -/
private noncomputable def summandι (S : ChainComplex AddCommGrpCat.{u} ℕ) {m k : ℕ}
    (α : ⦋m⦌ ⟶ ⦋k⦌) [Epi α] : S.X k ⟶ (Γ₀.obj S : SimplicialObject AddCommGrpCat.{u}) _⦋m⦌ :=
  ((Γ₀.splitting S).cofan (op ⦋m⦌)).inj (Splitting.IndexSet.mk α)

/-- If only `S.X n` is nonzero, the maps `⦋m⦌ ⟶ ⦋n⦌` that are not surjective act as zero on the
summand of the identity. -/
private lemma summandι_id_map_eq_zero (hS : ∀ k, k ≠ n → IsZero (S.X k)) {m : ℕ}
    (β : ⦋m⦌ ⟶ ⦋n⦌) (hβ : ¬ Epi β) :
    summandι S (𝟙 ⦋n⦌) ≫ (Γ₀.obj S).map β.op = 0 := by
  have hne : (image β).len ≠ n := by
    intro h
    have : IsIso (image.ι β) := (SimplexCategory.isIso_iff_of_mono _).2 h
    exact hβ (image.fac β ▸ epi_comp _ _)
  have h : summandι S (𝟙 ⦋n⦌) ≫ (Γ₀.obj S).map (image.ι β).op = 0 :=
    (Γ₀.Obj.mapMono_on_summand_id S (image.ι β)).trans
      ((congrArg (· ≫ _) ((hS _ hne).eq_of_tgt _ 0)).trans zero_comp)
  rw [← image.fac β, op_comp, Functor.map_comp, reassoc_of% h, zero_comp]

section Comparison

variable (e : S.X n ≃+ ℤ) (hS : ∀ k, k ≠ n → IsZero (S.X k))

/-- The generator of `Γ₀.obj S`. -/
private noncomputable def generator : (Γ₀.obj S : SimplicialObject AddCommGrpCat.{u}) _⦋n⦌ :=
  summandι S (𝟙 ⦋n⦌) (e.symm 1)

/-- The map that sends the identity of `⦋n⦌` to the generator. -/
private noncomputable def toGamma : freeStdSimplex.{u} n ⟶ Γ₀.obj S :=
  freeStdSimplexLift (generator e)

private lemma toGamma_id : (toGamma e).app (op ⦋n⦌) (simplexGen (𝟙 ⦋n⦌)) = generator e :=
  (freeStdSimplexHomEquiv (Γ₀.obj S) n).right_inv (generator e)

private lemma toGamma_of_epi {m : ℕ} (β : ⦋m⦌ ⟶ ⦋n⦌) [Epi β] :
    (toGamma e).app (op ⦋m⦌) (simplexGen β) = summandι S β (e.symm 1) := by
  refine (freeStdSimplexLift_app_simplexGen (generator e) β).trans ?_
  exact ConcreteCategory.congr_hom (Γ₀.Obj.map_epi_on_summand_id S β) (e.symm 1)

include hS in
private lemma toGamma_of_not_epi {m : ℕ} (β : ⦋m⦌ ⟶ ⦋n⦌) (hβ : ¬ Epi β) :
    (toGamma e).app (op ⦋m⦌) (simplexGen β) = 0 := by
  refine (freeStdSimplexLift_app_simplexGen (generator e) β).trans ?_
  exact ConcreteCategory.congr_hom (summandι_id_map_eq_zero hS β hβ) (e.symm 1)

private lemma mem_boundary_iff_not_epi {m : ℕ} (β : ⦋m⦌ ⟶ ⦋n⦌) :
    SSet.stdSimplex.objEquiv.{u}.symm β ∈ (SSet.boundary n).obj (op ⦋m⦌) ↔ ¬ Epi β := by
  rw [SimplexCategory.epi_iff_surjective]
  rfl

include hS in
private lemma freeBoundaryMap_toGamma : freeBoundaryMap n ≫ toGamma e = 0 := by
  refine free_hom_ext fun m ⟨x, hx⟩ => ?_
  obtain ⟨β, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
  exact (congrArg ((toGamma e).app (op ⦋m⦌)) (free_map_app_ofSimplex _ _)).trans
    (toGamma_of_not_epi e hS β ((mem_boundary_iff_not_epi β).1 hx))

/-- The comparison map from the quotient. -/
private noncomputable def fromCokernel : cokernel (freeBoundaryMap.{u} n) ⟶ Γ₀.obj S :=
  cokernel.desc _ (toGamma e) (freeBoundaryMap_toGamma e hS)

/-- The projection to the quotient in degree `m`. -/
private noncomputable abbrev proj (n m : ℕ) :
    (freeStdSimplex.{u} n) _⦋m⦌ ⟶ cokernel (freeBoundaryMap.{u} n) _⦋m⦌ :=
  (cokernel.π (freeBoundaryMap.{u} n)).app (op ⦋m⦌)

private lemma fromCokernel_proj {m : ℕ} (x : (freeStdSimplex.{u} n) _⦋m⦌) :
    (fromCokernel e hS).app (op ⦋m⦌) (proj n m x) = (toGamma e).app (op ⦋m⦌) x :=
  ConcreteCategory.congr_hom (congr_app
    (cokernel.π_desc _ (toGamma e) (freeBoundaryMap_toGamma e hS)) (op ⦋m⦌)) x

private lemma proj_of_not_epi {m : ℕ} (β : ⦋m⦌ ⟶ ⦋n⦌) (hβ : ¬ Epi β) :
    proj n m (simplexGen.{u} β) = 0 :=
  (congrArg (proj n m) (free_map_app_ofSimplex (SSet.boundary n).ι
    ⟨_, (mem_boundary_iff_not_epi β).2 hβ⟩)).symm.trans
    (ConcreteCategory.congr_hom (congr_app (cokernel.condition (freeBoundaryMap.{u} n)) (op ⦋m⦌)) _)

/-- The inverse of the comparison map on the summand of `α`. -/
private noncomputable def toCokernelSummand {m k : ℕ} (α : ⦋m⦌ ⟶ ⦋k⦌) :
    S.X k ⟶ cokernel (freeBoundaryMap.{u} n) _⦋m⦌ :=
  if h : k = n then
    AddCommGrpCat.ofHom ((zmultiplesHom _ (proj n m (simplexGen (h ▸ α)))).comp
      (h ▸ e : S.X k ≃+ ℤ).toAddMonoidHom)
  else 0

private lemma toCokernelSummand_apply {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (x : S.X n) :
    toCokernelSummand e α x = e x • proj n m (simplexGen α) := by
  rw [toCokernelSummand, dite_eq_left rfl]
  rfl

/-- The inverse of the comparison map in degree `m`. -/
private noncomputable def toCokernel (m : ℕ) :
    (Γ₀.obj S : SimplicialObject AddCommGrpCat.{u}) _⦋m⦌ ⟶
      cokernel (freeBoundaryMap.{u} n) _⦋m⦌ :=
  (Γ₀.splitting S).desc (op ⦋m⦌) fun B => toCokernelSummand e (m := m) (k := B.1.unop.len) B.e

private lemma toCokernel_summandι {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) [Epi α] (x : S.X n) :
    toCokernel e m (summandι S α x) = e x • proj n m (simplexGen α) :=
  (ConcreteCategory.congr_hom ((Γ₀.splitting S).ι_desc (op ⦋m⦌)
    (fun B => toCokernelSummand e (m := m) (k := B.1.unop.len) B.e) (Splitting.IndexSet.mk α))
    x).trans (toCokernelSummand_apply e α x)

private lemma fromCokernel_toCokernel (m : ℕ) :
    (fromCokernel e hS).app (op ⦋m⦌) ≫ toCokernel e m = 𝟙 _ := by
  rw [← cancel_epi (proj.{u} n m)]
  refine freeStdSimplex_obj_hom_ext fun β => ?_
  change toCokernel e m ((fromCokernel e hS).app (op ⦋m⦌) (proj n m (simplexGen β))) =
    proj n m (simplexGen β)
  rw [fromCokernel_proj]
  by_cases hβ : Epi β
  · rw [toGamma_of_epi, toCokernel_summandι, AddEquiv.apply_symm_apply, one_zsmul]
  · rw [toGamma_of_not_epi e hS β hβ, proj_of_not_epi β hβ, map_zero]

private lemma toCokernel_fromCokernel (m : ℕ) :
    toCokernel e m ≫ (fromCokernel e hS).app (op ⦋m⦌) = 𝟙 _ := by
  refine (Γ₀.splitting S).hom_ext' _ _ fun ⟨⟨⟨k⟩⟩, α, hα⟩ => ?_
  by_cases hk : k = n
  · subst hk
    have : Epi (X := ⦋m⦌) (Y := ⦋k⦌) α := hα
    refine ConcreteCategory.hom_ext _ _ fun (x : S.X k) => ?_
    change (fromCokernel e hS).app (op ⦋m⦌) (toCokernel e m (summandι S (m := m) (k := k) α x)) =
      summandι S (m := m) (k := k) α x
    rw [toCokernel_summandι, map_zsmul, fromCokernel_proj, toGamma_of_epi, ← map_zsmul]
    congr 1
    apply e.injective
    rw [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  · exact (hS k hk).eq_of_src _ _

/-- Let `S.X n` be isomorphic to `ℤ` and let the other terms of `S` be zero. Then `Γ₀.obj S` is the
quotient of the free simplicial abelian group on `Δ[n]` by the one on its boundary. -/
noncomputable def gammaIsoCokernel : Γ₀.obj S ≅ cokernel (freeBoundaryMap.{u} n) :=
  (NatIso.ofComponents (fun Δ => ⟨(fromCokernel e hS).app (op ⦋Δ.unop.len⦌),
    toCokernel e Δ.unop.len, fromCokernel_toCokernel e hS _, toCokernel_fromCokernel e hS _⟩)
    fun f => (fromCokernel e hS).naturality f).symm

/-- The isomorphism `gammaIsoCokernel` sends the generator of the summand of the identity to the
class of the identity. -/
theorem gammaIsoCokernel_hom_app_generator (e : S.X n ≃+ ℤ) (hS : ∀ k, k ≠ n → IsZero (S.X k)) :
    (gammaIsoCokernel e hS).hom.app (op ⦋n⦌)
        (((Γ₀.splitting S).cofan (op ⦋n⦌)).inj (Splitting.IndexSet.id (op ⦋n⦌)) (e.symm 1)) =
      (cokernel.π (freeBoundaryMap.{u} n)).app (op ⦋n⦌) (simplexGen (𝟙 ⦋n⦌)) := by
  refine (toCokernel_summandι e (𝟙 ⦋n⦌) (e.symm 1)).trans ?_
  rw [AddEquiv.apply_symm_apply, one_zsmul]

/-- There is exactly one isomorphism from `Γ₀.obj S` to the quotient that sends the generator of
the summand of the identity to the class of the identity. -/
theorem existsUnique_gammaIsoCokernel (e : S.X n ≃+ ℤ) (hS : ∀ k, k ≠ n → IsZero (S.X k)) :
    ∃! φ : Γ₀.obj S ≅ cokernel (freeBoundaryMap.{u} n),
      φ.hom.app (op ⦋n⦌)
          (((Γ₀.splitting S).cofan (op ⦋n⦌)).inj (Splitting.IndexSet.id (op ⦋n⦌)) (e.symm 1)) =
        (cokernel.π (freeBoundaryMap.{u} n)).app (op ⦋n⦌) (simplexGen (𝟙 ⦋n⦌)) := by
  refine ⟨gammaIsoCokernel e hS, gammaIsoCokernel_hom_app_generator e hS, fun φ hφ => ?_⟩
  have key {ψ : Γ₀.obj S ≅ cokernel (freeBoundaryMap.{u} n)}
      (hψ : ψ.hom.app (op ⦋n⦌) (generator e) = proj n n (simplexGen (𝟙 ⦋n⦌))) :
      cokernel.π (freeBoundaryMap.{u} n) ≫ ψ.inv = toGamma e := by
    refine (freeStdSimplexHomEquiv _ n).injective (Eq.trans ?_ (toGamma_id e).symm)
    change ψ.inv.app (op ⦋n⦌) (proj n n (simplexGen (𝟙 ⦋n⦌))) = generator e
    rw [← hψ]
    exact ConcreteCategory.congr_hom (congr_app ψ.hom_inv_id (op ⦋n⦌)) _
  refine Iso.symm_eq_iff.1 (Iso.ext ((cancel_epi (cokernel.π (freeBoundaryMap.{u} n))).1 ?_))
  exact (key hφ).trans (key (gammaIsoCokernel_hom_app_generator e hS)).symm

end Comparison

end HigherAlgebra.DoldKan
