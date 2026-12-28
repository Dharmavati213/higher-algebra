module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HASpec

/-- Higher Algebra, Notation 1.3.2.6. Let `A` be an additive category. The full subcategory `ChMinus`
of `ChainComplex A ℤ` consists of the complexes `M` such that `M.X n` is zero for all sufficiently
negative `n`. For `ChPlus` the objects are zero for all sufficiently positive `n`. An object is
isomorphic to zero when it is a zero object.
* A complex is in `ChMinus` exactly when, for some integer `a`, it is zero in all degrees below
  `a`. It is in `ChPlus` exactly when, for some `a`, it is zero in all degrees above `a`.
* Regrading by `n ↦ -n` is Mathlib's equivalence from chain complexes to cochain complexes. It
  restricts to an equivalence from `ChMinus` to the bounded above cochain complexes, and from
  `ChPlus` to the bounded below ones. These are written with Mathlib's `IsStrictlyLE` and
  `IsStrictlyGE`, as in Mathlib's `CochainComplex.minus` and `CochainComplex.plus`.

The differentials of a chain complex lower the degree. So the complexes in `ChMinus` are bounded
below in the homological grading and bounded above in the cohomological one. The comparison with
cochain complexes is not in the source. -/
def boundedComplexes : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
    let ChMinus : ObjectProperty (ChainComplex A ℤ) := fun M =>
      ∀ᶠ n : ℤ in Filter.atBot, IsZero (M.X n)
    let ChPlus : ObjectProperty (ChainComplex A ℤ) := fun M =>
      ∀ᶠ n : ℤ in Filter.atTop, IsZero (M.X n)
    let BoundedAbove : ObjectProperty (CochainComplex A ℤ) := fun K => ∃ a : ℤ, K.IsStrictlyLE a
    let BoundedBelow : ObjectProperty (CochainComplex A ℤ) := fun K => ∃ a : ℤ, K.IsStrictlyGE a
    let regrade := (ChainComplex.cochainComplexEquivalence A).functor
    (∀ M : ChainComplex A ℤ,
      (ChMinus M ↔ ∃ a : ℤ, ∀ n < a, IsZero (M.X n)) ∧
      (ChPlus M ↔ ∃ a : ℤ, ∀ n > a, IsZero (M.X n))) ∧
    (∃ E : ChMinus.FullSubcategory ≌ BoundedAbove.FullSubcategory,
      Nonempty (E.functor ⋙ BoundedAbove.ι ≅ ChMinus.ι ⋙ regrade)) ∧
    ∃ E : ChPlus.FullSubcategory ≌ BoundedBelow.FullSubcategory,
      Nonempty (E.functor ⋙ BoundedBelow.ι ≅ ChPlus.ι ⋙ regrade)

end HASpec
