module

public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# Composition of internal homs and maps of the arguments

Let `C` be a closed monoidal category. The composition `[X, Y] ⊗ [Y, Z] ⟶ [X, Z]` of internal homs
is natural in `X` and in `Z`, and it is dinatural in `Y`. This file states these facts for the
composites of two maps `a : P ⟶ [X, Y]` and `b : Q ⟶ [Y, Z]`. In this form they are easy to use for
subobjects of internal homs.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

universe v u

namespace HigherAlgebra.InternalHom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
  {X X' Y Y' Z Z' P Q : C}

/-- The map `X ⊗ (P ⊗ Q) ⟶ Z` of a composite of two maps to internal homs. -/
theorem uncurry_tensorHom_comp (a : P ⟶ (ihom X).obj Y) (b : Q ⟶ (ihom Y).obj Z) :
    uncurry ((a ⊗ₘ b) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X P Q).inv ≫ uncurry a ▷ Q ≫ uncurry b := by
  rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq,
    ← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom, tensorHom_def_assoc,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq]
  change (α_ X P Q).inv ≫ uncurry a ▷ Q ≫ Y ◁ b ≫ (ihom.ev Y).app Z = _
  rw [← uncurry_eq]

/-- Composition is natural in the last argument. -/
theorem tensorHom_comp_ihom_map (a : P ⟶ (ihom X).obj Y) (b : Q ⟶ (ihom Y).obj Z) (f : Z ⟶ Z') :
    ((a ⊗ₘ b) ≫ MonoidalClosed.comp X Y Z) ≫ (ihom X).map f =
      (a ⊗ₘ (b ≫ (ihom Y).map f)) ≫ MonoidalClosed.comp X Y Z' := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_tensorHom_comp, uncurry_tensorHom_comp, uncurry_natural_right,
    Category.assoc, Category.assoc]

/-- Composition is dinatural in the middle argument. -/
theorem ihom_map_tensorHom_comp (a : P ⟶ (ihom X).obj Y) (b : Q ⟶ (ihom Y').obj Z) (f : Y ⟶ Y') :
    ((a ≫ (ihom X).map f) ⊗ₘ b) ≫ MonoidalClosed.comp X Y' Z =
      (a ⊗ₘ (b ≫ (pre f).app Z)) ≫ MonoidalClosed.comp X Y Z := by
  apply uncurry_injective
  rw [uncurry_tensorHom_comp, uncurry_tensorHom_comp, uncurry_natural_right, uncurry_pre_app,
    comp_whiskerRight, Category.assoc]

/-- Composition is natural in the first argument. -/
theorem tensorHom_comp_pre_app (a : P ⟶ (ihom X).obj Y) (b : Q ⟶ (ihom Y).obj Z) (g : X' ⟶ X) :
    ((a ⊗ₘ b) ≫ MonoidalClosed.comp X Y Z) ≫ (pre g).app Z =
      ((a ≫ (pre g).app Y) ⊗ₘ b) ≫ MonoidalClosed.comp X' Y Z := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_tensorHom_comp, uncurry_tensorHom_comp, uncurry_pre_app,
    comp_whiskerRight, Category.assoc, associator_inv_naturality_left_assoc]

/-- The element of `[X, Y]` given by a map `X ⟶ Y`, in its two descriptions. -/
theorem id_comp_pre_app (f : X ⟶ Y) :
    MonoidalClosed.id Y ≫ (pre f).app Y = MonoidalClosed.id X ≫ (ihom X).map f := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_natural_right, MonoidalClosed.id_eq, MonoidalClosed.id_eq,
    uncurry_curry, uncurry_curry, rightUnitor_naturality]

end HigherAlgebra.InternalHom
