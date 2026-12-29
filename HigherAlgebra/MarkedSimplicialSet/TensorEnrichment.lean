module

public import HigherAlgebra.MarkedSimplicialSet.Tensor
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import HigherToposTheory.Chapter3.SharpSimplicialCartesianModel

/-!
# The simplicial category of marked simplicial sets with prescribed marked edges

The category `MarkedSSetOver S` is enriched in simplicial sets by the mapping spaces `Map♯`. The
full subcategory `MarkedOver T` inherits this enrichment. This file proves that the enrichment is
described by the functor `MarkedOver.tensor`, and that `X ⊗ K` is the tensor of `X` with `K` in the
enriched sense.

* `MarkedOver.tensorHomEquiv`: maps from `K` to the mapping space of `X` and `Y` are the same as
  morphisms `X ⊗ K ⟶ Y`. It is compatible with maps in `K`, with composition and with the maps
  that come from morphisms `X ⟶ Y`.
* `MarkedOver.mappingSpaceIso`: the mapping space of `X` and `Y` is the simplicial set whose
  `n`-simplices are the morphisms `X ⊗ Δⁿ ⟶ Y`.
* `MarkedOver.isIso_curry_tensorFamily`: composition with the family of the maps `X ⊗ k` for the
  simplices `k` of `K` is an isomorphism from the mapping space of `X ⊗ K` and `Y` to the simplicial
  set of maps from `K` to the mapping space of `X` and `Y`.

For the last statement we compare maps from a simplicial set `L` to both sides. By `tensorHomEquiv`
they are the morphisms `(X ⊗ K) ⊗ L ⟶ Y` and `X ⊗ (K × L) ⟶ Y`, and composition with the family
corresponds to composition with the rebracketing isomorphism.

For all marked simplicial sets over `S`, the library definitions `MarkedSSet.sharpTensorMappingIso`
and `MarkedSSet.sharpSliceTensorCotensor` treat the same tensor, with the simplicial set as the left
factor.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

noncomputable section

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- The enrichment of `MarkedOver T` in simplicial sets, restricted from the enrichment of all
marked simplicial sets over `S`. -/
instance : EnrichedOrdinaryCategory SSet.{u} (MarkedOver T) :=
  letI : EnrichedOrdinaryCategory SSet.{u} (MarkedSSetOver S) :=
    { toEnrichedCategory := sharpSliceEnrichment S
      homEquiv := fun {X Y} ↦ sharpMapOverUnitEquiv X Y
      homEquiv_id := sharpMapOverUnitEquiv_id
      homEquiv_comp := sharpMapOverUnitEquiv_comp }
  inferInstance

/-- Maps from `K` to the mapping space of `X` and `Y` are the morphisms `X ⊗ K ⟶ Y`. -/
def tensorHomEquiv (K : SSet.{u}) (X Y : MarkedOver T) :
    (K ⟶ (X ⟶[SSet.{u}] Y)) ≃ (((tensor T).obj X).obj K ⟶ Y) :=
  (sharpMapOverEquiv K X.obj Y.obj).trans
    { toFun φ := ObjectProperty.homMk (Over.homMk ((β_ X.obj.left (sharp.obj K)).hom ≫ φ.1)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) φ.2).trans
          (braiding_hom_snd_assoc _ _ _))))
      invFun f := ⟨(β_ X.obj.left (sharp.obj K)).inv ≫ f.hom.left,
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w f.hom)).trans
          (braiding_inv_fst_assoc _ _ _))⟩
      left_inv _ := Subtype.ext (Iso.inv_hom_id_assoc _ _)
      right_inv _ := ObjectProperty.hom_ext _
        (Over.OverMorphism.ext (Iso.hom_inv_id_assoc _ _)) }

/-- Restriction along a map `j : K ⟶ L` corresponds to composition with `X ⊗ j`. -/
theorem tensorHomEquiv_comp_left {K L : SSet.{u}} (j : K ⟶ L) (X Y : MarkedOver T)
    (g : L ⟶ (X ⟶[SSet.{u}] Y)) :
    tensorHomEquiv K X Y (j ≫ g) = ((tensor T).obj X).map j ≫ tensorHomEquiv L X Y g := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  change (β_ _ _).hom ≫ (sharpMapOverEquiv K X.obj Y.obj (j ≫ g)).1 =
    (X.obj.left ◁ sharp.map j) ≫ (β_ _ _).hom ≫ (sharpMapOverEquiv L X.obj Y.obj g).1
  have h : (sharpMapOverEquiv K X.obj Y.obj (j ≫ g)).1 =
      sharp.map j ▷ X.obj.left ≫ (sharpMapOverEquiv L X.obj Y.obj g).1 := by
    rw [← sharpTensorHomEquiv_left, ← sharpTensorHomEquiv_left,
      sharpTensorHomEquiv_comp_parameter]
    exact congrArg (· ≫ _) (tensorHom_id (sharp.map j) X.obj.left)
  rw [h, BraidedCategory.braiding_naturality_right_assoc]

/-- The composite of two families with the same parameter `K` corresponds to the composite of the
morphisms `X ⊗ K ⟶ Y` and `Y ⊗ K ⟶ Z` along the diagonal of `K`. -/
theorem tensorHomEquiv_lift_comp {K : SSet.{u}} (X Y Z : MarkedOver T)
    (a : K ⟶ (X ⟶[SSet.{u}] Y)) (b : K ⟶ (Y ⟶[SSet.{u}] Z)) :
    tensorHomEquiv K X Z (lift a b ≫ eComp SSet.{u} X Y Z) =
      tensorDiag X K ≫ ((tensor T).map (tensorHomEquiv K X Y a)).app K ≫
        tensorHomEquiv K Y Z b := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  change (β_ _ _).hom ≫ (sharpMapOverEquiv K X.obj Z.obj
      (lift a b ≫ sharpMapOverComp X.obj Y.obj Z.obj)).1 = lift (𝟙 _) (snd _ _) ≫
    ((β_ _ _).hom ≫ (sharpMapOverEquiv K X.obj Y.obj a).1) ▷ _ ≫ (β_ _ _).hom ≫ _
  rw [sharpMapOverEquiv_comp_families, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Composition with a morphism `f : Y ⟶ Z` on mapping spaces corresponds to composition with `f`
on morphisms out of the tensor. -/
theorem tensorHomEquiv_comp_right (K : SSet.{u}) (X : MarkedOver T) {Y Z : MarkedOver T}
    (g : K ⟶ (X ⟶[SSet.{u}] Y)) (f : Y ⟶ Z) :
    tensorHomEquiv K X Z (g ≫ eHomWhiskerLeft SSet.{u} X f) = tensorHomEquiv K X Y g ≫ f := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  have h : (sharpMapOverEquiv K X.obj Z.obj (g ≫ eHomWhiskerLeft SSet.{u} X f)).1 =
      (sharpMapOverEquiv K X.obj Y.obj g).1 ≫ f.hom.left :=
    (congrArg (fun k ↦ (sharpMapOverEquiv K X.obj Z.obj (g ≫ k)).1)
      (sharpSliceEnrichment_whiskerLeft X.obj f.hom)).trans
        (sharpMapOverEquiv_comp_postcomp X.obj f.hom g)
  exact (congrArg ((β_ _ _).hom ≫ ·) h).trans (Category.assoc _ _ _).symm

/-- The constant family at the identity of `X` corresponds to the projection `X ⊗ K ⟶ X`. -/
theorem tensorHomEquiv_id {K : SSet.{u}} (X : MarkedOver T) :
    tensorHomEquiv K X X (toUnit K ≫ eId SSet.{u} X) = tensorFst X K := by
  let b := (tensorHomEquiv K X _).symm (𝟙 (((tensor T).obj X).obj K))
  have h : lift (toUnit K ≫ eId SSet.{u} X) b ≫ eComp SSet.{u} X X _ = b := by
    have h' : lift (toUnit K ≫ eId SSet.{u} X) b =
        b ≫ (λ_ _).inv ≫ eId SSet.{u} X ▷ _ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h', Category.assoc, Category.assoc, e_id_comp, Category.comp_id]
  have h₁ := congrArg (tensorHomEquiv K X _) h
  rw [tensorHomEquiv_lift_comp, Equiv.apply_symm_apply, Category.comp_id] at h₁
  have h₂ := congrArg (· ≫ tensorFst X K) h₁
  simpa only [Category.assoc, tensor_map_app_comp_tensorFst, tensorDiag_comp_tensorFst_assoc,
    Category.id_comp] using h₂

/-- The constant family at a morphism `f : X ⟶ Y` corresponds to the projection `X ⊗ K ⟶ X`
followed by `f`. -/
theorem tensorHomEquiv_eHomEquiv {K : SSet.{u}} {X Y : MarkedOver T} (f : X ⟶ Y) :
    tensorHomEquiv K X Y (toUnit K ≫ eHomEquiv SSet.{u} f) = tensorFst X K ≫ f := by
  have h : eHomEquiv SSet.{u} f = eId SSet.{u} X ≫ eHomWhiskerLeft SSet.{u} X f := by
    rw [← Category.id_comp f, eHomEquiv_comp, eHomEquiv_id, Category.id_comp]
    simp [eHomWhiskerLeft, tensorHom_def, unitors_inv_equal]
  rw [h, ← Category.assoc, tensorHomEquiv_comp_right, tensorHomEquiv_id]

/-- The simplicial set whose `n`-simplices are the morphisms `X ⊗ Δⁿ ⟶ Y`. -/
abbrev mappingSpace (X Y : MarkedOver T) : SSet.{u} :=
  (SSet.stdSimplex ⋙ (tensor T).obj X).op ⋙ yoneda.obj Y

/-- The mapping space of `X` and `Y` has as `n`-simplices the morphisms `X ⊗ Δⁿ ⟶ Y`. -/
def mappingSpaceIso (X Y : MarkedOver T) : (X ⟶[SSet.{u}] Y) ≅ mappingSpace X Y :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso ((SSet.yonedaEquiv (n := n.unop)).symm.trans
    (tensorHomEquiv (SSet.stdSimplex.obj n.unop) X Y))) (fun {m n} a ↦ by
      ext s
      change tensorHomEquiv _ X Y ((SSet.yonedaEquiv (n := n.unop)).symm
          ((X ⟶[SSet.{u}] Y).map a.unop.op s)) =
        ((tensor T).obj X).map (SSet.stdSimplex.map a.unop) ≫
          tensorHomEquiv _ X Y (SSet.yonedaEquiv.symm s)
      rw [← tensorHomEquiv_comp_left, SSet.yonedaEquiv_symm_naturality_left])

/-- The morphism of a simplex of the mapping space, in terms of `tensorHomEquiv`. -/
theorem mappingSpaceIso_hom_app (X Y : MarkedOver T) (n : SimplexCategoryᵒᵖ)
    (s : (X ⟶[SSet.{u}] Y).obj n) :
    (mappingSpaceIso X Y).hom.app n s = tensorHomEquiv (SSet.stdSimplex.obj n.unop) X Y
      ((SSet.yonedaEquiv (n := n.unop)).symm s) :=
  rfl

/-- The simplices of a morphism `f : X ⟶ Y` are the composites `X ⊗ Δⁿ ⟶ X ⟶ Y`. -/
theorem mappingSpaceIso_eHomEquiv {X Y : MarkedOver T} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    (mappingSpaceIso X Y).hom.app n ((eHomEquiv SSet.{u} f).app n PUnit.unit) =
      tensorFst X (SSet.stdSimplex.obj n.unop) ≫ f :=
  (congrArg (tensorHomEquiv _ X Y)
    (SSet.yonedaEquiv_symm_comp (n := n.unop) _ (eHomEquiv SSet.{u} f)).symm).trans
      (tensorHomEquiv_eHomEquiv f)

/-- The composite of the simplices `X ⊗ Δⁿ ⟶ Y` and `Y ⊗ Δⁿ ⟶ Z` is formed along the diagonal
of `Δⁿ`. -/
theorem mappingSpaceIso_eComp (X Y Z : MarkedOver T) (n : SimplexCategoryᵒᵖ)
    (a : (X ⟶[SSet.{u}] Y).obj n) (b : (Y ⟶[SSet.{u}] Z).obj n) :
    (mappingSpaceIso X Z).hom.app n ((eComp SSet.{u} X Y Z).app n (a, b)) =
      tensorDiag X (SSet.stdSimplex.obj n.unop) ≫
        ((tensor T).map ((mappingSpaceIso X Y).hom.app n a)).app (SSet.stdSimplex.obj n.unop) ≫
          (mappingSpaceIso Y Z).hom.app n b := by
  rw [mappingSpaceIso_hom_app, mappingSpaceIso_hom_app, mappingSpaceIso_hom_app,
    ← tensorHomEquiv_lift_comp]
  exact congrArg _ ((SSet.yonedaEquiv_symm_comp (n := n.unop)
    (X := (X ⟶[SSet.{u}] Y) ⊗ (Y ⟶[SSet.{u}] Z)) (a, b) (eComp SSet.{u} X Y Z)).symm.trans
      (congrArg (· ≫ eComp SSet.{u} X Y Z) (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)))

/-- The map from `K` to the mapping space of `X` and `X ⊗ K` that sends a simplex `k : Δⁿ ⟶ K` to
`X ⊗ k`. -/
def tensorFamily (X : MarkedOver T) (K : SSet.{u}) :
    K ⟶ mappingSpace X (((tensor T).obj X).obj K) where
  app n := ↾fun k ↦ ((tensor T).obj X).map (SSet.yonedaEquiv.symm k)
  naturality m n a := by
    ext k
    change ((tensor T).obj X).map (SSet.yonedaEquiv.symm (K.map a k)) =
      ((tensor T).obj X).map (SSet.stdSimplex.map a.unop) ≫
        ((tensor T).obj X).map (SSet.yonedaEquiv.symm k)
    rw [← Functor.map_comp, SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- The family of the maps `X ⊗ k` corresponds to the identity of `X ⊗ K`. -/
theorem tensorFamily_comp_mappingSpaceIso_inv (X : MarkedOver T) (K : SSet.{u}) :
    tensorFamily X K ≫ (mappingSpaceIso X (((tensor T).obj X).obj K)).inv =
      (tensorHomEquiv K X _).symm (𝟙 _) := by
  rw [Iso.comp_inv_eq]
  ext n k
  change ((tensor T).obj X).map (SSet.yonedaEquiv.symm k) =
    tensorHomEquiv _ X _ ((SSet.yonedaEquiv (n := n.unop)).symm
      (((tensorHomEquiv K X _).symm (𝟙 _)).app n k))
  rw [← SSet.yonedaEquiv_symm_comp, tensorHomEquiv_comp_left, Equiv.apply_symm_apply,
    Category.comp_id]

/-- The object `X ⊗ K` is the tensor of `X` with `K` in the simplicial category `MarkedOver T`.
Composition with the family of the maps `X ⊗ k` is an isomorphism from the mapping space of
`X ⊗ K` and `Y` to the simplicial set of maps from `K` to the mapping space of `X` and `Y`. -/
theorem isIso_curry_tensorFamily (X Y : MarkedOver T) (K : SSet.{u}) :
    IsIso (curry (((tensorFamily X K ≫ (mappingSpaceIso X (((tensor T).obj X).obj K)).inv) ⊗ₘ
      𝟙 (((tensor T).obj X).obj K ⟶[SSet.{u}] Y)) ≫
        eComp SSet.{u} X (((tensor T).obj X).obj K) Y)) := by
  rw [tensorFamily_comp_mappingSpaceIso_inv]
  set c := ((tensorHomEquiv K X (((tensor T).obj X).obj K)).symm (𝟙 _) ⊗ₘ
    𝟙 (((tensor T).obj X).obj K ⟶[SSet.{u}] Y)) ≫ eComp SSet.{u} X _ Y with hc
  apply isIso_of_yoneda_map_bijective
  intro L
  let E : (L ⟶ (((tensor T).obj X).obj K ⟶[SSet.{u}] Y)) ≃
      (L ⟶ (ihom K).obj (X ⟶[SSet.{u}] Y)) :=
    (tensorHomEquiv L _ Y).trans ((tensorAssocIso X K L).homFromEquiv.trans
      ((tensorHomEquiv (K ⊗ L) X Y).symm.trans ((ihom.adjunction K).homEquiv L _)))
  have h : (fun a ↦ a ≫ curry c) = E := by
    funext a
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    change _ = uncurry (curry ((tensorHomEquiv (K ⊗ L) X Y).symm
      (tensorAssocInv X K L ≫ tensorHomEquiv L _ Y a)))
    rw [uncurry_curry, Equiv.eq_symm_apply]
    have h' : K ◁ a ≫ c = lift (fst K L ≫ (tensorHomEquiv K X _).symm (𝟙 _)) (snd K L ≫ a) ≫
        eComp SSet.{u} X (((tensor T).obj X).obj K) Y := by
      rw [hc, ← Category.assoc]
      congr 1
    rw [h', tensorHomEquiv_lift_comp, tensorHomEquiv_comp_left, tensorHomEquiv_comp_left,
      Equiv.apply_symm_apply, Category.comp_id, tensorAssocInv, Category.assoc, Category.assoc]
  exact h ▸ E.bijective

end

end HigherAlgebra.MarkedOver
