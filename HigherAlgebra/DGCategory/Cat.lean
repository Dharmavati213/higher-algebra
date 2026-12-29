module

public import HigherAlgebra.DGCategory.Functor
public import Mathlib.CategoryTheory.Category.Cat

/-!
# The category of differential graded categories

The differential graded categories over a commutative ring `k`, with objects in a fixed universe,
are the objects of a category `DGCat k`. The morphisms are the differential graded functors. The
homotopy category is a functor from `DGCat k` to the category of categories.
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace HigherAlgebra

/-- A differential graded category over `k` together with its type of objects. -/
structure DGCat (k : Type u) [CommRing k] where
  /-- The type of objects. -/
  carrier : Type w
  /-- The differential graded category. -/
  str : DGCategory.{w, v} k carrier

namespace DGCat

variable {k : Type u} [CommRing k]

/-- The category of differential graded categories and differential graded functors. -/
instance category : Category.{max w v} (DGCat.{w, v} k) where
  Hom D E := DGFunctor D.str E.str
  id D := DGFunctor.id D.str
  comp F G := F.comp G
  id_comp F := F.id_comp
  comp_id F := F.comp_id
  assoc F G H := F.comp_assoc G H

/-- The homotopy category is a functor from differential graded categories to categories. -/
def homotopyCategoryFunctor (k : Type u) [CommRing k] : DGCat.{w, v} k ⥤ Cat.{v, w} where
  obj D := @Cat.of D.carrier D.str.homotopyCategory
  map {D E} F :=
    letI := D.str.homotopyCategory
    letI := E.str.homotopyCategory
    (DGFunctor.mapHomotopyCategory F).toCatHom
  map_id D := by
    let _ := D.str.homotopyCategory
    refine congrArg Functor.toCatHom (Functor.hext (fun _ => rfl) fun X Y f => ?_)
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
    rfl
  map_comp {D E E'} F G := by
    let _ := D.str.homotopyCategory
    let _ := E'.str.homotopyCategory
    refine congrArg Functor.toCatHom (Functor.hext (fun _ => rfl) fun X Y f => ?_)
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
    rfl

/-- The homotopy category functor sends a differential graded functor `F` to the functor that maps
the class of a cycle `f` of degree `0` to the class of its image under `F`. -/
theorem homotopyCategoryFunctor_map_mk {D E : DGCat.{w, v} k} (F : D ⟶ E) {X Y : D.carrier}
    (f : D.str.zeroCycles X Y) :
    ((homotopyCategoryFunctor k).map F).toFunctor.map
        (Submodule.Quotient.mk f : D.str.HomotopyHom X Y) =
      (Submodule.Quotient.mk (DGFunctor.mapCycles F X Y f) :
        E.str.HomotopyHom (DGFunctor.obj F X) (DGFunctor.obj F Y)) :=
  rfl

end DGCat

end HigherAlgebra
