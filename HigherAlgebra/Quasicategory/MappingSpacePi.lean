module

public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Mapping spaces of a product of simplicial sets

The right mapping space of a product between two vertices is the product of the right mapping spaces
of the factors. The comparison map has the maps induced by the projections as components.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (rightMappingSpace rightMappingSpaceHomEquiv
  rightMappingSpaceMap rightMappingSpaceMap_homEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- The mapping spaces of a product are the products of the mapping spaces of the factors. -/
theorem isIso_lift_rightMappingSpaceMap_π {J : Type u} {Y : J → SSet.{u}} (x y : (∏ᶜ Y) _⦋0⦌) :
    IsIso (Pi.lift fun j ↦ rightMappingSpaceMap (Pi.π Y j) x y) := by
  let D := ∏ᶜ fun j ↦ rightMappingSpace ((Pi.π Y j).app (op ⦋0⦌) x) ((Pi.π Y j).app (op ⦋0⦌) y)
  let v (j : J) := rightMappingSpaceHomEquiv D _ _ (Pi.π (fun j ↦ rightMappingSpace
    ((Pi.π Y j).app (op ⦋0⦌) x) ((Pi.π Y j).app (op ⦋0⦌) y)) j)
  let t : D ⟶ rightMappingSpace x y := (rightMappingSpaceHomEquiv D x y).symm
    ⟨Pi.lift fun j ↦ (v j).val, by
      refine Pi.hom_ext _ _ fun j ↦ ?_
      rw [Category.assoc, Pi.lift_comp_π]
      exact (v j).property.1.trans (SSet.const_comp x (Pi.π Y j)).symm, by
      refine Pi.hom_ext _ _ fun j ↦ ?_
      rw [Category.assoc, Pi.lift_comp_π]
      exact (v j).property.2.trans (SSet.const_comp y (Pi.π Y j)).symm⟩
  have ht (j : J) : t ≫ rightMappingSpaceMap (Pi.π Y j) x y = Pi.π (fun j ↦ rightMappingSpace
      ((Pi.π Y j).app (op ⦋0⦌) x) ((Pi.π Y j).app (op ⦋0⦌) y)) j := by
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [rightMappingSpaceMap_homEquiv, Equiv.apply_symm_apply, Pi.lift_comp_π]
  refine ⟨t, ?_, ?_⟩
  · apply (rightMappingSpaceHomEquiv _ x y).injective
    apply Subtype.ext
    refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [← rightMappingSpaceMap_homEquiv, ← rightMappingSpaceMap_homEquiv, Category.assoc, ht,
      Pi.lift_comp_π, Category.id_comp]
  · refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Category.assoc, Pi.lift_comp_π, ht, Category.id_comp]

end HigherAlgebra.Quasicategory
