module

public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Marked simplicial sets over a base with prescribed marked edges

Let `S` be a simplicial set and let `T` be a set of edges of `S`. The category `MarkedOver T`
consists of the marked simplicial sets with a map to `S` that sends every marked edge into `T`.
It is a full subcategory of the category `MarkedSSetOver S`.

If `T` contains the degenerate edges, then `S` with the marked edges `T` is a marked simplicial set
`B`. A map of marked simplicial sets to `B` is a map to `S` that sends marked edges into `T`. So
`MarkedOver T` is the category of marked simplicial sets over `B`. The functor
`MarkedOver.toOver B` makes this precise. It is an equivalence and a bijection on objects.
-/

@[expose] public section

open CategoryTheory
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- The marked simplicial sets over `S` whose marked edges have image in `T`. -/
abbrev markedEdgesIn {S : SSet.{u}} (T : Set ((Δ[1] : SSet.{u}) ⟶ S)) :
    ObjectProperty (MarkedSSetOver S) :=
  fun X ↦ ∀ e ∈ X.left.marked, e ≫ X.hom.hom ∈ T

/-- The category of marked simplicial sets over `S` whose marked edges have image in `T`. -/
abbrev MarkedOver {S : SSet.{u}} (T : Set ((Δ[1] : SSet.{u}) ⟶ S)) : Type (u + 1) :=
  (markedEdgesIn T).FullSubcategory

namespace MarkedOver

/-- A morphism in `MarkedOver T` is determined by its map of simplicial sets. -/
theorem hom_ext {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)} {X Y : MarkedOver T}
    {f g : X ⟶ Y} (h : f.hom.left.hom = g.hom.left.hom) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (MarkedSSet.hom_ext h))

variable (B : MarkedSSet.{u})

/-- A marked simplicial set over `B.obj` whose marked edges have marked image is a marked
simplicial set over `B`. The underlying marked simplicial set and the map do not change. -/
def toOver : MarkedOver B.marked ⥤ Over B where
  obj X := Over.mk (⟨X.obj.hom.hom, fun he ↦ X.property _ he⟩ : X.obj.left ⟶ B)
  map g := Over.homMk g.hom.left
    (MarkedSSet.hom_ext (congrArg (fun k ↦ k.hom) (Over.w g.hom)))

instance : (toOver B).Faithful where
  map_injective {X Y _ _} h := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (congrArg (fun k : (toOver B).obj X ⟶ (toOver B).obj Y ↦ k.left) h))

instance : (toOver B).Full where
  map_surjective g := ⟨ObjectProperty.homMk (Over.homMk g.left
    (MarkedSSet.hom_ext (congrArg (fun k ↦ k.hom) (Over.w g)))), rfl⟩

/-- The functor `toOver B` is a bijection on objects. -/
theorem toOver_obj_bijective : Function.Bijective (toOver B).obj := by
  constructor
  · rintro ⟨⟨X, ⟨⟨⟩⟩, f⟩, hX⟩ ⟨⟨Y, ⟨⟨⟩⟩, g⟩, hY⟩ h
    have h' : (⟨X, f.hom⟩ : Σ X : MarkedSSet.{u}, (X.obj ⟶ B.obj)) = ⟨Y, g.hom⟩ :=
      congrArg (fun Z : Over B ↦ (⟨Z.left, Z.hom.hom⟩ :
        Σ X : MarkedSSet.{u}, (X.obj ⟶ B.obj))) h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj h'
    obtain rfl : f = g := MarkedSSet.hom_ext (eq_of_heq h')
    rfl
  · rintro ⟨X, ⟨⟨⟩⟩, f⟩
    exact ⟨⟨MarkedSSetOver.mk X f.hom, fun _ he ↦ f.map_mem he⟩, rfl⟩

/-- Marked simplicial sets over `B.obj` whose marked edges have marked image are the same as
marked simplicial sets over `B`. -/
theorem toOver_isEquivalence : (toOver B).IsEquivalence where
  essSurj := (toOver B).essSurj_of_surj (toOver_obj_bijective B).surjective

end MarkedOver

end HigherAlgebra
