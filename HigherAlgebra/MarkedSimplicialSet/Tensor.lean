module

public import HigherAlgebra.MarkedSimplicialSet.RestrictedMarking
public import HigherToposTheory.Chapter3.MarkedInternalHom

/-!
# The tensor of a marked simplicial set over a base with a simplicial set

Let `X` be a marked simplicial set over `S` whose marked edges have image in `T`, and let `K` be a
simplicial set. The product of `X` with `K`, where all edges of `K` are marked, maps to `S` through
the projection to `X`. Its marked edges again have image in `T`. This defines a functor
`MarkedOver.tensor` in `X` and `K` with values in `MarkedOver T`.

The projection `MarkedOver.tensorFst X K : X ⊗ K ⟶ X` is an isomorphism for `K = Δ[0]`, and the
rebracketing map `MarkedOver.tensorAssoc X K L : (X ⊗ K) ⊗ L ⟶ X ⊗ (K × L)` is an isomorphism.
Its inverse is built from the diagonal map `MarkedOver.tensorDiag`.

For all marked simplicial sets over `S`, the library functor `MarkedSSet.sharpTensorBifunctor` gives
the same product with the simplicial set as the left factor. Here it is the right factor.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open HigherToposTheory.MarkedSSet (sharp sharpHomEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

variable (T) in
/-- The functor that sends `X` and `K` to the product of `X` with `K`, where all edges of `K` are
marked. The map to `S` is the projection to `X` followed by the map of `X`. -/
def tensor : MarkedOver T ⥤ SSet.{u} ⥤ MarkedOver T where
  obj X :=
    { obj K := ⟨Over.mk (fst X.obj.left (sharp.obj K) ≫ X.obj.hom),
        fun e he ↦ X.property (e ≫ fst X.obj.left.obj K) he.1⟩
      map k := ObjectProperty.homMk (Over.homMk (X.obj.left ◁ sharp.map k)
        (whiskerLeft_fst_assoc _ _ _))
      map_id K := hom_ext (MonoidalCategory.whiskerLeft_id X.obj.left.obj K)
      map_comp k l := hom_ext (MonoidalCategory.whiskerLeft_comp X.obj.left.obj k l) }
  map g :=
    { app K := ObjectProperty.homMk (Over.homMk (g.hom.left ▷ sharp.obj K)
        ((whiskerRight_fst_assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w g.hom))))
      naturality _ _ k := hom_ext (whisker_exchange g.hom.left.hom k) }
  map_id X := by
    ext K : 2
    exact hom_ext (MonoidalCategory.id_whiskerRight X.obj.left.obj K)
  map_comp g h := by
    ext K : 2
    exact hom_ext (MonoidalCategory.comp_whiskerRight g.hom.left.hom h.hom.left.hom K)

/-- The projection from the tensor `X ⊗ K` to `X`. -/
def tensorFst (X : MarkedOver T) (K : SSet.{u}) : ((tensor T).obj X).obj K ⟶ X :=
  ObjectProperty.homMk (Over.homMk (fst X.obj.left (sharp.obj K)) rfl)

/-- The map `X ⊗ K ⟶ (X ⊗ K) ⊗ K` given by the diagonal of `K`. -/
def tensorDiag (X : MarkedOver T) (K : SSet.{u}) :
    ((tensor T).obj X).obj K ⟶ ((tensor T).obj (((tensor T).obj X).obj K)).obj K :=
  ObjectProperty.homMk (Over.homMk (lift (𝟙 _) (snd X.obj.left (sharp.obj K)))
    ((lift_fst_assoc _ _ _).trans (Category.id_comp _)))

/-- The projection from the tensor to `X` is natural in `X`. -/
@[reassoc]
theorem tensor_map_app_comp_tensorFst {X Y : MarkedOver T} (f : X ⟶ Y) (K : SSet.{u}) :
    ((tensor T).map f).app K ≫ tensorFst Y K = tensorFst X K ≫ f :=
  hom_ext (whiskerRight_fst f.hom.left.hom K)

/-- The map given by the diagonal is a section of the projection. -/
@[reassoc (attr := simp)]
theorem tensorDiag_comp_tensorFst (X : MarkedOver T) (K : SSet.{u}) :
    tensorDiag X K ≫ tensorFst (((tensor T).obj X).obj K) K = 𝟙 _ :=
  hom_ext (lift_fst (𝟙 (X.obj.left.obj ⊗ K)) (snd X.obj.left.obj K))

/-- The rebracketing map `(X ⊗ K) ⊗ L ⟶ X ⊗ (K × L)`. -/
def tensorAssoc (X : MarkedOver T) (K L : SSet.{u}) :
    ((tensor T).obj (((tensor T).obj X).obj K)).obj L ⟶ ((tensor T).obj X).obj (K ⊗ L) :=
  ObjectProperty.homMk (Over.homMk
    (lift (fst (X.obj.left ⊗ sharp.obj K) (sharp.obj L) ≫ fst X.obj.left (sharp.obj K))
      ((sharpHomEquiv _ (K ⊗ L)).symm ((α_ X.obj.left.obj K L).hom ≫ snd _ _)))
    ((lift_fst_assoc _ _ _).trans (Category.assoc _ _ _)))

/-- The map `X ⊗ (K × L) ⟶ (X ⊗ K) ⊗ L` that duplicates `K × L` and projects to the factors. -/
def tensorAssocInv (X : MarkedOver T) (K L : SSet.{u}) :
    ((tensor T).obj X).obj (K ⊗ L) ⟶ ((tensor T).obj (((tensor T).obj X).obj K)).obj L :=
  tensorDiag X (K ⊗ L) ≫ ((tensor T).map (((tensor T).obj X).map (fst K L))).app (K ⊗ L) ≫
    ((tensor T).obj (((tensor T).obj X).obj K)).map (snd K L)

/-- The rebracketing isomorphism `(X ⊗ K) ⊗ L ≅ X ⊗ (K × L)`. -/
def tensorAssocIso (X : MarkedOver T) (K L : SSet.{u}) :
    ((tensor T).obj (((tensor T).obj X).obj K)).obj L ≅ ((tensor T).obj X).obj (K ⊗ L) where
  hom := tensorAssoc X K L
  inv := tensorAssocInv X K L
  hom_inv_id := by
    apply hom_ext
    change lift (fst (X.obj.left.obj ⊗ K) L ≫ fst X.obj.left.obj K)
        ((α_ X.obj.left.obj K L).hom ≫ snd _ _) ≫
      lift (𝟙 _) (snd _ _) ≫ (_ ◁ fst K L) ▷ _ ≫ _ ◁ snd K L = 𝟙 _
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply hom_ext
    change (lift (𝟙 _) (snd _ _) ≫ (_ ◁ fst K L) ▷ _ ≫ _ ◁ snd K L) ≫
      lift (fst (X.obj.left.obj ⊗ K) L ≫ fst X.obj.left.obj K)
        ((α_ X.obj.left.obj K L).hom ≫ snd _ _) = 𝟙 _
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The rebracketing map `(X ⊗ K) ⊗ L ⟶ X ⊗ (K × L)` is an isomorphism. -/
instance isIso_tensorAssoc (X : MarkedOver T) (K L : SSet.{u}) : IsIso (tensorAssoc X K L) :=
  (tensorAssocIso X K L).isIso_hom

/-- The projection `X ⊗ Δ[0] ⟶ X` is an isomorphism. -/
instance isIso_tensorFst_point (X : MarkedOver T) : IsIso (tensorFst X Δ[0]) := by
  let t : X.obj.left.obj ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from _
  refine ⟨ObjectProperty.homMk (Over.homMk (lift (𝟙 _) ((sharpHomEquiv _ _).symm t))
    ((lift_fst_assoc _ _ _).trans (Category.id_comp _))), hom_ext ?_, hom_ext (lift_fst _ t)⟩
  change fst X.obj.left.obj Δ[0] ≫ lift (𝟙 _) t = 𝟙 _
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end HigherAlgebra.MarkedOver
