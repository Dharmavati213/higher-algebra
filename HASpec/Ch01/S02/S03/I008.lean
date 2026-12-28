module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Definition 1.2.3.8. The unnormalized chain complex of a semisimplicial object
and of a simplicial object of an additive category `A`.

A semisimplicial object is a functor on the opposite of Mathlib's `SemiSimplexCategory`, whose
morphisms are the injective monotone maps. There are three claims.
* Exactly one injective monotone map `[n] → [n + 1]` has an image that does not contain `i`. It is
  `Fin.succAboveOrderEmb i`. The face `d_i` is the map induced by it.
* Let `D X n : X_{n + 1} ⟶ X_n` be the sum of the `(-1)^i d_i` over `0 ≤ i ≤ n + 1`. Two
  consecutive maps `D X (n + 1)` and `D X n` compose to zero. So there is a chain complex
  `C X` with terms `X_n` and differentials `D X n`, for every semisimplicial object `X`.
* For a simplicial object `Y`, the complex obtained in this way from the underlying semisimplicial
  object is Mathlib's `alternatingFaceMapComplex`.

The map `D X n` is the printed `d(n + 1)`. A complex that ends with zeros in negative degrees is
replaced by a `ChainComplex A ℕ`. Additivity of `A` is read as a `Preadditive` structure and
finite biproducts. -/
def unnormalizedComplex : Prop :=
  (∀ (n : ℕ) (i : Fin (n + 2)) (f : ⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ),
    i ∉ Set.range (SemiSimplexCategory.homEquiv f) ↔
      SemiSimplexCategory.homEquiv f = i.succAboveOrderEmb) ∧
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
    let face (X : SemiSimplexCategoryᵒᵖ ⥤ A) (n : ℕ) (i : Fin (n + 2)) :
        X.obj (op ⦋n + 1⦌ₛ) ⟶ X.obj (op ⦋n⦌ₛ) :=
      X.map (SemiSimplexCategory.homEquiv.symm i.succAboveOrderEmb).op
    let D (X : SemiSimplexCategoryᵒᵖ ⥤ A) (n : ℕ) : X.obj (op ⦋n + 1⦌ₛ) ⟶ X.obj (op ⦋n⦌ₛ) :=
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • face X n i
    ∃ h : ∀ (X : SemiSimplexCategoryᵒᵖ ⥤ A) (n : ℕ), D X (n + 1) ≫ D X n = 0,
      let C (X : SemiSimplexCategoryᵒᵖ ⥤ A) : ChainComplex A ℕ :=
        ChainComplex.of (fun n => X.obj (op ⦋n⦌ₛ)) (D X) (h X)
      (∀ (X : SemiSimplexCategoryᵒᵖ ⥤ A) (n : ℕ), (C X).d (n + 1) n = D X n) ∧
      ∀ Y : SimplicialObject A,
        C (SemiSimplexCategory.toSimplexCategory.op ⋙ Y) =
          (AlgebraicTopology.alternatingFaceMapComplex A).obj Y

end HASpec
