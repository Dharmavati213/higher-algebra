module

public import HigherAlgebra.ColoredOperad.Basic
public import Mathlib.CategoryTheory.Category.Basic

/-!
# The underlying category of a colored operad

The colors of a colored operad are the objects of a category. A morphism from `X` to `Y` is an
operation with the single input `X`, indexed by `PUnit`, and with output `Y`. The category laws are
the unit laws and associativity of the operad for maps between one-element types.

`ColoredOperad.category` is this structure on the type of colors itself. The type synonym
`ColoredOperad.Underlying` carries it as an instance.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace HigherAlgebra

namespace ColoredOperad

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v}
  (C : ColoredOperad O Mul)

/-- The operations with one input, their units and their composition. -/
abbrev categoryStruct : CategoryStruct.{v} O where
  Hom X Y := Mul PUnit (fun _ ↦ X) Y
  id X := C.one X
  comp φ ψ := C.comp (Equiv.sigmaPUnit PUnit) (fun _ _ ↦ rfl) (fun _ ↦ φ) ψ

/-- The category structure on the colors of a colored operad. -/
abbrev category : Category.{v} O where
  toCategoryStruct := C.categoryStruct
  id_comp φ := C.one_comp φ
  comp_id φ := (C.comp_one_eq_relabel (F := fun _ ↦ PUnit) _ (Equiv.refl _) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ φ)).trans (C.relabel_eq_self _ (fun _ ↦ rfl) _ φ)
  assoc {W X Y _} φ ψ χ := C.assoc (W := fun _ ↦ W) (X := fun _ ↦ X) (Y := fun _ ↦ Y)
    (Equiv.sigmaPUnit PUnit) (Equiv.sigmaPUnit PUnit) (Equiv.sigmaPUnit PUnit)
    (fun _ ↦ Equiv.sigmaPUnit PUnit) (fun _ _ _ ↦ rfl) (fun _ ↦ φ) (fun _ ↦ ψ) χ

/-- The operations with one input are the morphisms of exactly one category with the given units
and composition. -/
theorem existsUnique_category :
    ∃! D : Category.{v} O, D.toCategoryStruct = C.categoryStruct := by
  refine ⟨C.category, rfl, fun D hD ↦ ?_⟩
  cases D
  cases hD
  rfl

/-- The colors of a colored operad as the objects of its underlying category. -/
@[nolint unusedArguments]
def Underlying (_ : ColoredOperad O Mul) : Type u := O

instance : Category.{v} C.Underlying := C.category

end ColoredOperad

end HigherAlgebra
