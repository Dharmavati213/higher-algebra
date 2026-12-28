module

public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.1.2.3. In an additive category, given by the four conditions of
Definition 1.1.2.1, composition is bilinear for the printed sum of morphisms. The printed sum is
therefore the addition of an enrichment over abelian groups, expressed as a Mathlib `Preadditive`
structure. -/
def compositionBilinear : Prop :=
  ∀ (A : Type u) [Category.{v} A] [HasFiniteProducts A] [HasFiniteCoproducts A] [HasZeroObject A]
    [HasZeroMorphisms A]
    [∀ X Y : A, IsIso
      (coprod.desc (prod.lift (𝟙 X) 0) (prod.lift 0 (𝟙 Y)) : X ⨿ Y ⟶ X ⨯ Y)],
    let sum {X Y : A} (f g : X ⟶ Y) : X ⟶ Y := prod.lift (𝟙 X) (𝟙 X) ≫ prod.map f g ≫
      inv (coprod.desc (prod.lift (𝟙 Y) 0) (prod.lift 0 (𝟙 Y)) : Y ⨿ Y ⟶ Y ⨯ Y) ≫
        coprod.desc (𝟙 Y) (𝟙 Y)
    (∀ (X Y : A) (f : X ⟶ Y), ∃ g : X ⟶ Y, sum f g = 0) →
      (∀ (X Y Z : A) (f f' : X ⟶ Y) (g : Y ⟶ Z), sum f f' ≫ g = sum (f ≫ g) (f' ≫ g)) ∧
      (∀ (X Y Z : A) (f : X ⟶ Y) (g g' : Y ⟶ Z), f ≫ sum g g' = sum (f ≫ g) (f ≫ g')) ∧
      ∃ _ : Preadditive A, ∀ (X Y : A) (f g : X ⟶ Y), f + g = sum f g

end HASpec
