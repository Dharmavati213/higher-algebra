module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.1.2.4. In a category satisfying conditions (1)–(3) of Definition
1.1.2.1, the identity matrix `X ⨿ Y ⟶ X ⨯ Y`, invertible by condition (3), is natural in `X` and
`Y`. The category has binary biproducts, and the identity matrix is the composite of the
comparisons of `X ⊞ Y` with the coproduct and with the product. This makes the direct sum `X ⊞ Y`
canonically both. Condition (4), the existence of negatives, is not needed. -/
def directSum : Prop :=
  ∀ (A : Type u) [Category.{v} A] [HasFiniteProducts A] [HasFiniteCoproducts A] [HasZeroObject A]
    [HasZeroMorphisms A]
    [∀ X Y : A, IsIso
      (coprod.desc (prod.lift (𝟙 X) 0) (prod.lift 0 (𝟙 Y)) : X ⨿ Y ⟶ X ⨯ Y)],
    let matrix (X Y : A) : X ⨿ Y ⟶ X ⨯ Y :=
      coprod.desc (prod.lift (𝟙 X) 0) (prod.lift 0 (𝟙 Y))
    (∀ (X Y X' Y' : A) (f : X ⟶ X') (g : Y ⟶ Y'),
      coprod.map f g ≫ matrix X' Y' = matrix X Y ≫ prod.map f g) ∧
    ∃ _ : HasBinaryBiproducts A, ∀ X Y : A,
      matrix X Y = (biprod.isoCoprod X Y).inv ≫ (biprod.isoProd X Y).hom

end HASpec
