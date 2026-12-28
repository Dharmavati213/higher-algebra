module

public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HASpec

/-- Higher Algebra, Definition 1.1.2.1. The four printed conditions on a category hold exactly
when it has finite products and admits a Mathlib `Preadditive` structure. Under the first three
conditions the printed sum makes each hom set a commutative monoid with identity the zero
morphism. The last clause is not printed in this item. It says that every `Preadditive` structure
has the printed sum as its addition, so the comparison does not depend on a choice.

The sum of `f` and `g` is the printed composite `X ⟶ X ⨯ X ⟶ Y ⨯ Y ⟶ Y ⨿ Y ⟶ Y`. A category
with a zero object has a unique `HasZeroMorphisms` structure, given by factoring through it. -/
def additiveCategory : Prop :=
  ∀ (A : Type u) [Category.{v} A],
    ((∃ (_ : HasFiniteProducts A) (_ : HasFiniteCoproducts A) (_ : HasZeroObject A)
        (_ : HasZeroMorphisms A)
        (_ : ∀ X Y : A, IsIso
          (coprod.desc (prod.lift (𝟙 X) 0) (prod.lift 0 (𝟙 Y)) : X ⨿ Y ⟶ X ⨯ Y)),
        ∀ (X Y : A) (f : X ⟶ Y), ∃ g : X ⟶ Y,
          prod.lift (𝟙 X) (𝟙 X) ≫ prod.map f g ≫
            inv (coprod.desc (prod.lift (𝟙 Y) 0) (prod.lift 0 (𝟙 Y)) : Y ⨿ Y ⟶ Y ⨯ Y) ≫
              coprod.desc (𝟙 Y) (𝟙 Y) = 0) ↔
      HasFiniteProducts A ∧ Nonempty (Preadditive A)) ∧
    (∀ [HasFiniteProducts A] [HasFiniteCoproducts A] [HasZeroObject A] [HasZeroMorphisms A]
        [∀ X Y : A, IsIso
          (coprod.desc (prod.lift (𝟙 X) 0) (prod.lift 0 (𝟙 Y)) : X ⨿ Y ⟶ X ⨯ Y)]
        (X Y : A),
      let sum (f g : X ⟶ Y) : X ⟶ Y := prod.lift (𝟙 X) (𝟙 X) ≫ prod.map f g ≫
        inv (coprod.desc (prod.lift (𝟙 Y) 0) (prod.lift 0 (𝟙 Y)) : Y ⨿ Y ⟶ Y ⨯ Y) ≫
          coprod.desc (𝟙 Y) (𝟙 Y)
      (∀ f g h, sum (sum f g) h = sum f (sum g h)) ∧ (∀ f g, sum f g = sum g f) ∧
        ∀ f, sum f 0 = f) ∧
    ∀ [HasFiniteProducts A] [HasFiniteCoproducts A] [Preadditive A]
        [∀ X Y : A, IsIso
          (coprod.desc (prod.lift (𝟙 X) 0) (prod.lift 0 (𝟙 Y)) : X ⨿ Y ⟶ X ⨯ Y)]
        (X Y : A) (f g : X ⟶ Y),
      f + g = prod.lift (𝟙 X) (𝟙 X) ≫ prod.map f g ≫
        inv (coprod.desc (prod.lift (𝟙 Y) 0) (prod.lift 0 (𝟙 Y)) : Y ⨿ Y ⟶ Y ⨯ Y) ≫
          coprod.desc (𝟙 Y) (𝟙 Y)

end HASpec
