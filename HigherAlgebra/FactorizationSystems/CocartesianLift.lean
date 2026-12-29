module

public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Fibrations.RelativeInitialVertices
import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
-- The vertex `edgeToUndercategoryVertex` occurs in the definition of orthogonal edges. Its own
-- definition is not exposed, and no public lemma gives its value. The proofs below unfold it.
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Lifting factorization systems along coCartesian edges

Let `p : C ⟶ D` be an inner fibration of quasicategories with a factorization system on `D`. If the
edges of the left class have coCartesian lifts with any given source, then the coCartesian edges
over the left class and all edges over the right class form a factorization system on `C`.

The main step is that a coCartesian edge `f` is left orthogonal to an edge `g` as soon as the image
of `f` is left orthogonal to the image of `g`. This holds for every map `p` of quasicategories.
Both classes are closed under composition with equivalences. Closure under retracts follows from
this, the orthogonality and the factorizations, by
`isFactorizationSystem_of_isOrthogonal_of_exists`.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open HigherAlgebra.Fibrations
open LeanFormalizations.Quasicategories (
  isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first isCocartesianEdge_of_invStruct)
open scoped Simplicial

universe u

namespace HigherAlgebra.FactorizationSystems

variable {C D : SSet.{u}}

private theorem edgeSource_comp_eq (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    𝟙 _ ≫ (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C) ≫ p =
      SSet.const (edgeSource (f ≫ p)) := by
  rw [Category.id_comp, SSet.const_comp]
  rfl

private theorem homEquiv_const_edgeToUndercategoryVertex (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (simplicialUndercategoryHomEquiv (SSet.const (edgeSource f)) _
      (SSet.const (edgeToUndercategoryVertex f) : (Δ[0] : SSet.{u}) ⟶ _)).val =
      (simplicialJoinStdIso 0 0).hom ≫ f := by
  have h : (simplicialUndercategoryVertexEquiv (SSet.const (edgeSource f))
      (edgeToUndercategoryVertex f)).val = (simplicialJoinStdIso 0 0).hom ≫ f :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h₀ : (SSet.const (edgeToUndercategoryVertex f) : (Δ[0] : SSet.{u}) ⟶ _) =
      SSet.yonedaEquiv.symm (edgeToUndercategoryVertex f) := (SSet.yonedaEquiv_symm_zero _).symm
  rw [h₀, ← h, simplicialUndercategoryVertexEquiv_apply_val]

private theorem const_edgeToUndercategoryVertex_change (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (h : 𝟙 _ ≫ SSet.const (edgeSource f) ≫ p = SSet.const (edgeSource (f ≫ p))) :
    (SSet.const (edgeToUndercategoryVertex f) : (Δ[0] : SSet.{u}) ⟶ _) ≫
        simplicialUndercategoryChange (SSet.const (edgeSource f)) (𝟙 _) p h =
      SSet.const (edgeToUndercategoryVertex (f ≫ p)) := by
  apply (simplicialUndercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, homEquiv_const_edgeToUndercategoryVertex]
  exact (Category.assoc _ _ _).trans (homEquiv_const_edgeToUndercategoryVertex (f ≫ p)).symm

/-- A coCartesian edge `f` is left orthogonal to an edge `g` if the image of `f` is left orthogonal
to the image of `g`. -/
theorem isOrthogonal_of_isCocartesianEdge [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D)
    {f g : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsCocartesianEdge p f)
    (h : IsOrthogonal (f ≫ p) (g ≫ p)) : IsOrthogonal f g := by
  rw [isOrthogonal_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop] at h ⊢
  intro U πU gU hgU
  have : (simplicialUndercategory (SSet.const (edgeSource f) :
      (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory := quasicategory_simplicialUndercategory _
  have : (simplicialUndercategory (SSet.const (edgeSource (f ≫ p)) :
      (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory := quasicategory_simplicialUndercategory _
  have hs := edgeSource_comp_eq p f
  refine (hasSimplicialHomotopyInverse_fiberSquareTop_iff
    (isRelativeInitialVertex_of_isCocartesianEdge hf _ hs) gU).2 ?_
  have h' := h (gU ≫ simplicialUndercategoryChange _ (𝟙 _) p hs) (by
    rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc]
    exact congrArg (· ≫ p) hgU)
  rw [← const_edgeToUndercategoryVertex_change p f hs] at h'
  exact h'

private theorem firstOuterHornInitialEdge_zero :
    (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge 0 :
      Δ[1] ⟶ (Λ[0 + 0 + 2, 0] : SSet.{u})) = horn₂₀.ι₀₁ := by
  rw [← cancel_mono (horn (0 + 0 + 2) 0).ι,
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
  decide

private theorem δ_one_comp_eq_const_edgeSource (f : (Δ[1] : SSet.{u}) ⟶ C) :
    stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const (edgeSource f) := by
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp]

/-- If the first edge of a triangle in `D` has a coCartesian lift, then the triangle lifts with this
first edge and any given long edge. -/
private theorem exists_triangle_of_isCocartesianEdge (p : C ⟶ D) {e h : (Δ[1] : SSet.{u}) ⟶ C}
    (he : IsCocartesianEdge p e) (hs : stdSimplex.δ (1 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ h)
    (τ : (Δ[2] : SSet.{u}) ⟶ D) (h₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = e ≫ p)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = h ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ (2 : Fin 3) ≫ σ = e ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = h ∧ σ ≫ p = τ := by
  let d := horn₂₀.isPushout.desc e h hs
  have d₂ : horn₂₀.ι₀₁ ≫ d = e := horn₂₀.isPushout.inl_desc _ _ _
  have d₁ : horn₂₀.ι₀₂ ≫ d = h := horn₂₀.isPushout.inr_desc _ _ _
  have sq : CommSq d (horn 2 0).ι p τ := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, d₂, ← Category.assoc, horn.ι_ι, h₂]
    · rw [← Category.assoc, d₁, ← Category.assoc, horn.ι_ι, h₁]⟩
  have hd : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 ≫ d = e := by
    rw [firstOuterHornInitialEdge_zero]
    exact d₂
  obtain ⟨⟨σ, hσ, hσ'⟩⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p e).1 he 0 sq hd)
  have hσ₀ : (horn 2 (0 : Fin 3)).ι ≫ σ = d := hσ
  refine ⟨σ, ?_, ?_, hσ'⟩
  · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, hσ₀]
    exact d₂
  · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, hσ₀]
    exact d₁

/-- Let `p : C ⟶ D` be an inner fibration of quasicategories and let `(SL, SR)` be a factorization
system on `D`. If every edge of `SL` has a coCartesian lift with any given source over its source,
then the coCartesian edges over `SL` and the edges over `SR` form a factorization system on `C`. -/
theorem isFactorizationSystem_of_exists_isCocartesianEdge (C D : SSet.{u}) [C.Quasicategory]
    [D.Quasicategory] (p : C ⟶ D) [InnerFibration p] (SL SR : Set ((Δ[1] : SSet.{u}) ⟶ D))
    (F : IsFactorizationSystem SL SR)
    (hp : ∀ (x : C _⦋0⦌) (a : (Δ[1] : SSet.{u}) ⟶ D), a ∈ SL → edgeSource a = p.app (op ⦋0⦌) x →
      ∃ e : (Δ[1] : SSet.{u}) ⟶ C, edgeSource e = x ∧ e ≫ p = a ∧ IsPCocartesianEdge p e) :
    IsFactorizationSystem {e | IsPCocartesianEdge p e ∧ e ≫ p ∈ SL} {e | e ≫ p ∈ SR} := by
  have he' {e : (Δ[1] : SSet.{u}) ⟶ C} (he : IsEquivalenceEdge e) : IsEquivalenceEdge (e ≫ p) :=
    UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor he p
  refine isFactorizationSystem_of_isOrthogonal_of_exists ?_ ?_ ?_ ?_
  · intro f g hf hg
    exact isOrthogonal_of_isCocartesianEdge p hf.1 (F.orthogonal hf.2 hg)
  · intro h
    obtain ⟨τ, h₁, h₂, h₀⟩ := F.exists_factorization (h ≫ p)
    have hs : edgeSource (stdSimplex.δ (2 : Fin 3) ≫ τ) = p.app (op ⦋0⦌) (edgeSource h) := by
      have key : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
        stdSimplex.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl
      have key' := congrArg (· ≫ τ) key
      rw [Category.assoc, Category.assoc, h₁, δ_one_comp_eq_const_edgeSource,
        δ_one_comp_eq_const_edgeSource] at key'
      have := congrArg SSet.yonedaEquiv key'
      rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
    obtain ⟨e, hes, hep, he⟩ := hp _ _ h₂ hs
    obtain ⟨σ, hσ₂, rfl, rfl⟩ := exists_triangle_of_isCocartesianEdge p he
      (by rw [δ_one_comp_eq_const_edgeSource, δ_one_comp_eq_const_edgeSource, hes]) τ hep.symm h₁
    refine ⟨σ, rfl, ⟨by rwa [hσ₂], by rwa [Category.assoc]⟩, ?_⟩
    change (_ ≫ σ) ≫ p ∈ SR
    rwa [Category.assoc]
  · intro σ hσ he
    refine ⟨?_, ?_⟩
    · apply (isCocartesianEdge_iff_shared p _).2
      have h₂ := (isCocartesianEdge_iff_shared p _).1 hσ.1
      refine (isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first p σ h₂).1 ?_
      exact isCocartesianEdge_of_invStruct p _ ((isIso_homMk_iff_nonempty_invStruct _).1 he)
    · rw [Category.assoc]
      refine F.left_comp (σ ≫ p) ?_ ?_
      · rw [← Category.assoc]; exact hσ.2
      · rw [← Category.assoc]; exact F.left_of_isEquivalenceEdge (he' he)
  · intro σ hσ he
    change (_ ≫ σ) ≫ p ∈ SR
    rw [Category.assoc]
    refine F.right_comp (σ ≫ p) ?_ ?_
    · rw [← Category.assoc]; exact F.right_of_isEquivalenceEdge (he' he)
    · rw [← Category.assoc]; exact hσ

end HigherAlgebra.FactorizationSystems
