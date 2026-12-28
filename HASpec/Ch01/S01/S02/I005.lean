module

public import Mathlib.CategoryTheory.Triangulated.Triangulated

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe v u

namespace HASpec

/-- Higher Algebra, Definition 1.1.2.5. Let `D` be an additive category, `T` an equivalence from
`D` to itself and `S` a collection of diagrams `X ⟶ Y ⟶ Z ⟶ T X`. The printed axioms (TR1)–(TR4)
hold for `T` and `S` exactly when `D` is triangulated in the sense of Mathlib, for some shift by
the integers whose shift by one is identified with `T` and whose distinguished triangles are
those of `S` under this identification.

The printed data contain only the translation functor `T`. Mathlib asks for a coherent action of
the integers by additive functors, so its existence is part of the claim. Additivity of `D` is
read through Definition 1.1.2.1 as a `Preadditive` structure and finite products. In (TR4) the
objects `U`, `V`, `W` stand for `Y/X`, `Z/Y`, `Z/X`. -/
def triangulatedCategory : Prop :=
  ∀ (D : Type u) [Category.{v} D] [Preadditive D] [HasFiniteProducts D] [HasZeroObject D]
    (T : D ⥤ D) [T.IsEquivalence]
    (S : ∀ ⦃X Y Z : D⦄, (X ⟶ Y) → (Y ⟶ Z) → (Z ⟶ T.obj X) → Prop),
    ((∀ (X Y : D) (f : X ⟶ Y), ∃ (Z : D) (g : Y ⟶ Z) (h : Z ⟶ T.obj X), S f g h) ∧
      (∀ (X Y Z X' Y' Z' : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X)
          (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ T.obj X')
          (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z'),
        f ≫ b.hom = a.hom ≫ f' → g ≫ c.hom = b.hom ≫ g' → h ≫ T.map a.hom = c.hom ≫ h' →
          S f g h → S f' g' h') ∧
      (∀ X : D, S (𝟙 X) (0 : X ⟶ 0) (0 : 0 ⟶ T.obj X)) ∧
      (∀ (X Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X),
        S f g h ↔ S g h (-T.map f)) ∧
      (∀ (X Y Z X' Y' Z' : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X)
          (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ T.obj X') (a : X ⟶ X') (b : Y ⟶ Y'),
        S f g h → S f' g' h' → f ≫ b = a ≫ f' →
          ∃ c : Z ⟶ Z', g ≫ c = b ≫ g' ∧ h ≫ T.map a = c ≫ h') ∧
      ∀ (X Y Z U V W : D) (f : X ⟶ Y) (u : Y ⟶ U) (d : U ⟶ T.obj X)
          (g : Y ⟶ Z) (v : Z ⟶ V) (d' : V ⟶ T.obj Y) (w : Z ⟶ W) (d'' : W ⟶ T.obj X),
        S f u d → S g v d' → S (f ≫ g) w d'' →
          ∃ (φ : U ⟶ W) (ψ : W ⟶ V) (θ : V ⟶ T.obj U), S φ ψ θ ∧
            u ≫ φ = g ≫ w ∧ φ ≫ d'' = d ∧ w ≫ ψ = v ∧
              ψ ≫ d' = d'' ≫ T.map f ∧ θ = d' ≫ T.map u) ↔
      ∃ (_ : HasShift D ℤ) (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (P : Pretriangulated D)
        (e : shiftFunctor D (1 : ℤ) ≅ T),
        IsTriangulated D ∧
          ∀ (X Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X),
            S f g h ↔ Triangle.mk f g (h ≫ e.inv.app X) ∈ P.distinguishedTriangles

end HASpec
