module

public import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.HomotopicMorphisms

/-!
# Lifting cylinders along fibrations

Two composable homotopies `K × Δ¹ ⟶ X` over a prism `K × Δ² ⟶ S` have a common extension to the
prism if `X ⟶ S` is an inner fibration. Two lifts of one map along a trivial Kan fibration are
joined by a homotopy over that map.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet HigherToposTheory
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

variable {K X S : SSet.{u}}

/-- Two composable cylinders over the faces 01 and 12 of a prism extend to the prism, if the
projection is an inner fibration. -/
theorem exists_prism_lift (p : X ⟶ S) [InnerFibration p] (b : K ⊗ (Δ[2] : SSet.{u}) ⟶ S)
    (F G : K ⊗ (Δ[1] : SSet.{u}) ⟶ X) (h : ι₁ ≫ F = ι₀ ≫ G)
    (hF : F ≫ p = K ◁ stdSimplex.δ (2 : Fin 3) ≫ b)
    (hG : G ≫ p = K ◁ stdSimplex.δ (0 : Fin 3) ≫ b) :
    ∃ T : K ⊗ (Δ[2] : SSet.{u}) ⟶ X, T ≫ p = b ∧
      K ◁ stdSimplex.δ (2 : Fin 3) ≫ T = F ∧ K ◁ stdSimplex.δ (0 : Fin 3) ≫ T = G := by
  let P := horn₂₁.isPushout.map (tensorLeft K)
  have hcommon : K ◁ stdSimplex.δ (0 : Fin 2) ≫ F = K ◁ stdSimplex.δ (1 : Fin 2) ≫ G := by
    have h₁ : K ◁ stdSimplex.δ (0 : Fin 2) = fst K Δ[0] ≫ ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have h₀ : K ◁ stdSimplex.δ (1 : Fin 2) = fst K Δ[0] ≫ ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [h₀, h₁, Category.assoc, Category.assoc, h]
  let H := P.desc F G hcommon
  have hH₂ : K ◁ horn₂₁.ι₀₁ ≫ H = F := P.inl_desc _ _ _
  have hH₀ : K ◁ horn₂₁.ι₁₂ ≫ H = G := P.inr_desc _ _ _
  have hδ₂ : horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have hδ₀ : horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
  have sq : CommSq H (K ◁ (horn.{u} 2 1).ι) p b := ⟨by
    apply P.hom_ext
    · change K ◁ horn₂₁.ι₀₁ ≫ H ≫ p = K ◁ horn₂₁.ι₀₁ ≫ K ◁ (horn.{u} 2 1).ι ≫ b
      rw [reassoc_of% hH₂, hF, ← MonoidalCategory.whiskerLeft_comp_assoc, hδ₂]
    · change K ◁ horn₂₁.ι₁₂ ≫ H ≫ p = K ◁ horn₂₁.ι₁₂ ≫ K ◁ (horn.{u} 2 1).ι ≫ b
      rw [reassoc_of% hH₀, hG, ← MonoidalCategory.whiskerLeft_comp_assoc, hδ₀]⟩
  have hi : innerAnodyneExtensions (K ◁ (horn.{u} 2 1).ι) :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).whiskerLeft K
  have : HasLiftingProperty (K ◁ (horn.{u} 2 1).ι) p := hi _ (mem_innerFibrations p)
  refine ⟨sq.lift, sq.fac_right, ?_, ?_⟩
  · rw [← hδ₂, MonoidalCategory.whiskerLeft_comp, Category.assoc, sq.fac_left, hH₂]
  · rw [← hδ₀, MonoidalCategory.whiskerLeft_comp, Category.assoc, sq.fac_left, hH₀]

/-- Two lifts of a map along a trivial Kan fibration are joined by a homotopy that is constant
after projection. -/
theorem exists_cylinder_lift_of_trivialKanFibrations {p : X ⟶ S} (hp : trivialKanFibrations p)
    {f g : K ⟶ X} (h : f ≫ p = g ≫ p) :
    ∃ k : K ⊗ (Δ[1] : SSet.{u}) ⟶ X, ι₀ ≫ k = f ∧ ι₁ ≫ k = g ∧ k ≫ p = fst K Δ[1] ≫ f ≫ p := by
  have hm : Mono (coprod.desc (ι₀ : K ⟶ K ⊗ (Δ[1] : SSet.{u})) ι₁) :=
    mono_coprod_desc_const_endpoints K Δ[1] fun h => by
      simpa using stdSimplex.obj₀Equiv.symm.injective h
  have s : CommSq (coprod.desc f g) (coprod.desc (ι₀ : K ⟶ K ⊗ (Δ[1] : SSet.{u})) ι₁) p
      (fst K Δ[1] ≫ f ≫ p) := ⟨by
    ext1
    · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, ι₀_fst_assoc]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, ι₁_fst_assoc, h]⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  have := hp _ hm
  refine ⟨s.lift, ?_, ?_, s.fac_right⟩
  · simpa only [coprod.inl_desc_assoc, coprod.inl_desc] using coprod.inl ≫= s.fac_left
  · simpa only [coprod.inr_desc_assoc, coprod.inr_desc] using coprod.inr ≫= s.fac_left

end HigherAlgebra.Fibrations
