module

public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import Mathlib.CategoryTheory.Adjunction.Mates
import HigherToposTheory.Chapter1.EnrichedDiagramLimits

/-!
# Cotensors from right adjoints of the tensor

Let `C` be a simplicial category with a tensor `X ⊗ K`, so that maps `X ⊗ K ⟶ Y` correspond to maps
`K ⟶ Map(X, Y)`, and assume that the maps `Map(X ⊗ K, Y) ⟶ Map(X, Y) ^ K` are isomorphisms. If every
functor `X ↦ X ⊗ K` has a right adjoint `R K`, then `R` is a cotensor: the maps between the functors
`R K` are the mates of the maps `X ⊗ K ⟶ X ⊗ L`, and `Map(X, R K Y) ⟶ Map(X, Y) ^ K` is an
isomorphism. The construction `SimplicialTensorCotensor.ofAdjunctions` gives the resulting data.
-/

@[expose] public section

open CategoryTheory Functor Limits Opposite SSet MonoidalCategory MonoidalClosed
open HigherToposTheory

universe w u

namespace HigherAlgebra.SimplicialCategory

noncomputable section

variable {C : Type u} [Category.{w} C] {tensor : C ⥤ SSet.{w} ⥤ C} {R : SSet.{w} → C ⥤ C}
  (adj : ∀ K, tensor.flip.obj K ⊣ R K)

/-- The right adjoints of the functors `X ↦ X ⊗ K`, as a functor in `K`. -/
def cotensorOfAdjunctions : SSet.{w}ᵒᵖ ⥤ C ⥤ C where
  obj K := R K.unop
  map {K L} j := conjugateEquiv (adj K.unop) (adj L.unop) (tensor.flip.map j.unop)
  map_id K := by simp
  map_comp j k := by simp

/-- The functors `X ↦ X ⊗ K` and `cotensorOfAdjunctions` are adjoint in two variables. -/
def cotensorAdjunction : tensor.flip ⊣₂ cotensorOfAdjunctions adj :=
  ParametrizedAdjunction.mk' adj fun {K L} j {X Y} g ↦ by
    have h : ((adj K).homEquiv X Y).symm ((adj L).homEquiv X Y g ≫
        (conjugateEquiv (adj L) (adj K) (tensor.flip.map j)).app Y) =
          (tensor.flip.map j).app X ≫ g := by
      rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, conjugateEquiv_counit,
        NatTrans.naturality_assoc, ← Adjunction.homEquiv_counit, Equiv.symm_apply_apply]
    exact ((Equiv.symm_apply_eq _).1 h).symm

variable [EnrichedOrdinaryCategory SSet.{w} C]

private theorem eComp_whiskerLeft {X P Q Y : C} {U K : SSet.{w}} (a : U ⟶ (X ⟶[SSet.{w}] P))
    (b : P ⟶ Q) (k : K ⟶ (Q ⟶[SSet.{w}] Y)) :
    K ◁ (a ≫ eHomWhiskerLeft SSet.{w} X b) ≫ (β_ K (X ⟶[SSet.{w}] Q)).hom ≫
      (X ⟶[SSet.{w}] Q) ◁ k ≫ eComp SSet.{w} X Q Y = (β_ U K).inv ≫
        U ◁ (k ≫ eHomWhiskerRight SSet.{w} b Y) ≫ (a ⊗ₘ 𝟙 _) ≫ eComp SSet.{w} X P Y := by
  rw [BraidedCategory.braiding_naturality_right_assoc, tensorHom_id,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
    comp_whiskerRight_assoc, EnrichedFunctorCategory.eComp_middle, whisker_exchange_assoc,
    SymmetricCategory.braiding_swap_eq_inv_braiding]
  simp only [whisker_exchange_assoc]

variable (tensorHom : tensor ⊣₂ eHomFunctor SSet.{w} C)
  (isIso_tensor : ∀ (X Y : C) (K : SSet.{w}), IsIso (curry ((((tensorHom.adj X).unit.app K) ⊗ₘ
    𝟙 (((tensor.obj X).obj K) ⟶[SSet.{w}] Y)) ≫ eComp SSet.{w} X ((tensor.obj X).obj K) Y)))

include isIso_tensor in
/-- The map `Map(X, R K Y) ⟶ Map(X, Y) ^ K` is an isomorphism. -/
theorem isIso_cotensorComparison (X Y : C) (K : SSet.{w}) :
    IsIso (curry ((β_ K (X ⟶[SSet.{w}] (R K).obj Y)).hom ≫
      (X ⟶[SSet.{w}] (R K).obj Y) ◁ tensorHom.homEquiv ((adj K).counit.app Y) ≫
        eComp SSet.{w} X ((R K).obj Y) Y)) := by
  apply isIso_of_yoneda_map_bijective
  intro U
  let cm := curry ((((tensorHom.adj X).unit.app U) ⊗ₘ
      𝟙 (((tensor.obj X).obj U) ⟶[SSet.{w}] Y)) ≫ eComp SSet.{w} X ((tensor.obj X).obj U) Y)
  have : IsIso cm := isIso_tensor X Y U
  let E : (U ⟶ (X ⟶[SSet.{w}] (R K).obj Y)) ≃ (U ⟶ (ihom K).obj (X ⟶[SSet.{w}] Y)) :=
    (((tensorHom.adj X).homEquiv U _).symm).trans (((adj K).homEquiv _ Y).symm.trans
      (((tensorHom.adj _).homEquiv K Y).trans ((asIso cm).homToEquiv.trans
        (((ihom.adjunction U).homEquiv K _).symm.trans
          ((β_ U K).homFromEquiv.trans ((ihom.adjunction K).homEquiv U _))))))
  refine Eq.mp (congrArg Function.Bijective ?_) E.bijective
  funext a
  let b : (tensor.obj X).obj U ⟶ (R K).obj Y := ((tensorHom.adj X).homEquiv U _).symm a
  have hb : a = (tensorHom.adj X).unit.app U ≫ eHomWhiskerLeft SSet.{w} X b :=
    (Equiv.apply_symm_apply _ _).symm.trans ((tensorHom.adj X).homEquiv_unit (f := b))
  have h1 : (tensorHom.adj ((tensor.obj X).obj U)).homEquiv K Y (((adj K).homEquiv _ Y).symm b) =
      tensorHom.homEquiv ((adj K).counit.app Y) ≫ eHomWhiskerRight SSet.{w} b Y := by
    refine Eq.trans ?_ (tensorHom.homEquiv_naturality_one b _)
    rw [Adjunction.homEquiv_counit]
    rfl
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry]
  change uncurry (curry ((β_ U K).inv ≫ uncurry ((tensorHom.adj ((tensor.obj X).obj U)).homEquiv
    K Y (((adj K).homEquiv _ Y).symm b) ≫ cm))) = _
  rw [uncurry_curry, h1, hb]
  refine Eq.trans (congrArg _ ?_) (eComp_whiskerLeft _ b _).symm
  exact (uncurry_natural_left _ _).trans (congrArg _ (uncurry_curry _))

/-- A tensor whose functors `X ↦ X ⊗ K` have right adjoints gives a tensor and a cotensor. -/
def _root_.HigherToposTheory.SimplicialTensorCotensor.ofAdjunctions :
    SimplicialTensorCotensor (C := C) where
  tensor := tensor
  cotensor := cotensorOfAdjunctions adj
  tensorHom := tensorHom
  tensorCotensor := cotensorAdjunction adj
  isIso_tensor := isIso_tensor
  isIso_cotensor X Y K := isIso_cotensorComparison adj tensorHom isIso_tensor X Y K

end

end HigherAlgebra.SimplicialCategory
