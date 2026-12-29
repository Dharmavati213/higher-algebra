module

public import HigherAlgebra.ColoredOperad.Category
public import Mathlib.CategoryTheory.Functor.Basic

/-!
# Morphisms of colored operads

A morphism of colored operads is a map `F` of colors with maps `Φ` of operations that respect units
and composition. `ColoredOperad.IsHom C D F Φ` states these two conditions. Such maps also respect
relabelling, and they give a functor between the underlying categories.
-/

@[expose] public section

open CategoryTheory

universe u u' v v' w

namespace HigherAlgebra

namespace ColoredOperad

variable {O : Type u} {O' : Type u'} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v}
  {Mul' : ∀ (I : Type w) [Finite I], (I → O') → O' → Type v'}

/-- The maps `F` of colors and `Φ` of operations form a morphism of colored operads. -/
structure IsHom (C : ColoredOperad O Mul) (D : ColoredOperad O' Mul') (F : O → O')
    (Φ : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O},
      Mul I X Y → Mul' I (fun i ↦ F (X i)) (F Y)) : Prop where
  /-- Units go to units. -/
  one : ∀ X, Φ (C.one X) = D.one (F X)
  /-- Composites go to composites. -/
  comp : ∀ {I J : Type w} [Finite I] [Finite J] {G : J → Type w} [∀ j, Finite (G j)]
    (e : (Σ j, G j) ≃ I) {X : I → O} {W : ∀ j, G j → O} {Y : J → O} {Z : O}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩)) (φ : ∀ j, Mul (G j) (W j) (Y j)) (ψ : Mul J Y Z),
    Φ (C.comp e h φ ψ) = D.comp e (fun j a ↦ congrArg F (h j a)) (fun j ↦ Φ (φ j)) (Φ ψ)

namespace IsHom

variable {C : ColoredOperad O Mul} {D : ColoredOperad O' Mul'} {F : O → O'}
  {Φ : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O}, Mul I X Y → Mul' I (fun i ↦ F (X i)) (F Y)}

/-- A morphism of colored operads commutes with relabelling. -/
theorem relabel (h : IsHom C D F Φ) {I I' : Type w} [Finite I] [Finite I'] (σ : I ≃ I') {X : I → O}
    {X' : I' → O} {Y : O} (hX : ∀ i, X i = X' (σ i)) (φ : Mul I' X' Y) :
    Φ (C.relabel σ hX φ) = D.relabel σ (fun i ↦ congrArg F (hX i)) (Φ φ) := by
  refine (h.comp _ _ _ _).trans ?_
  exact congrArg (fun α ↦ D.comp ((Equiv.sigmaPUnit I').trans σ.symm)
    (fun i _ ↦ by simp [hX]) α (Φ φ)) (funext fun i ↦ h.one _)

/-- A morphism of colored operads gives a functor between the underlying categories. -/
@[simps]
def functor (h : IsHom C D F Φ) : C.Underlying ⥤ D.Underlying where
  obj X := F X
  map f := Φ f
  map_id X := h.one X
  map_comp _ _ := h.comp _ _ _ _

end IsHom

end ColoredOperad

end HigherAlgebra
