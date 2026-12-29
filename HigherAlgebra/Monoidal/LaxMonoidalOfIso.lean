module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Transport of lax monoidal structures along isomorphisms of functors

Let `e : F ≅ G` be a natural isomorphism of functors between monoidal categories. If `F` is lax
monoidal, then so is `G`. The unit map of `G` is the unit map of `F` followed by `e`. The tensor map
of `G` is the tensor map of `F`, preceded by the inverse of `e` on both factors and followed by `e`.
Mathlib has the same construction for monoidal functors, `Functor.Monoidal.transport`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace HigherAlgebra

open Functor.LaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {F G : C ⥤ D} [F.LaxMonoidal]

/-- A functor that is isomorphic to a lax monoidal functor is lax monoidal. -/
@[implicit_reducible]
def laxMonoidalOfIso (e : F ≅ G) : G.LaxMonoidal where
  ε := ε F ≫ e.hom.app _
  μ X Y := (e.inv.app X ⊗ₘ e.inv.app Y) ≫ μ F X Y ≫ e.hom.app _
  μ_natural_left _ _ := by simp [NatTrans.whiskerRight_app_tensor_app_assoc]
  μ_natural_right _ _ := by simp [NatTrans.whiskerLeft_app_tensor_app_assoc]
  associativity X Y Z := by
    have h1 : ((e.inv.app X ⊗ₘ e.inv.app Y) ≫ μ F X Y ≫ e.hom.app _) ▷ G.obj Z ≫
        (e.inv.app (X ⊗ Y) ⊗ₘ e.inv.app Z) =
        ((e.inv.app X ⊗ₘ e.inv.app Y) ⊗ₘ e.inv.app Z) ≫ μ F X Y ▷ F.obj Z := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom]
      simp
    have h2 : G.obj X ◁ ((e.inv.app Y ⊗ₘ e.inv.app Z) ≫ μ F Y Z ≫ e.hom.app _) ≫
        (e.inv.app X ⊗ₘ e.inv.app (Y ⊗ Z)) =
        (e.inv.app X ⊗ₘ (e.inv.app Y ⊗ₘ e.inv.app Z)) ≫ F.obj X ◁ μ F Y Z := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom]
      simp
    simp only [Category.assoc] at h1 h2 ⊢
    rw [reassoc_of% h1, reassoc_of% h2, ← associator_naturality_assoc, ← e.hom.naturality,
      Functor.LaxMonoidal.associativity_assoc]
  left_unitality X := by
    simp only [← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app,
      Category.comp_id, Category.id_comp]
    rw [← e.hom.naturality, ← Category.comp_id (e.inv.app X), ← Category.id_comp (ε F),
      ← tensorHom_comp_tensorHom]
    simp
  right_unitality X := by
    simp only [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app,
      Category.comp_id, Category.id_comp]
    rw [← e.hom.naturality, ← Category.comp_id (e.inv.app X), ← Category.id_comp (ε F),
      ← tensorHom_comp_tensorHom]
    simp

end HigherAlgebra
