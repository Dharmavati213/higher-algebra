module

public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HASpec

/-- Higher Algebra, Theorem 1.2.3.7. For every additive category `A` the Dold–Kan construction,
from nonnegatively graded chain complexes to simplicial objects of `A`, is full and faithful. If
`A` is idempotent complete, it is an equivalence of categories.

The functor is Mathlib's `AlgebraicTopology.DoldKan.Γ₀`. Construction 1.2.3.5 compares it with the
printed definition. Complexes over the integers that vanish in negative degrees are replaced by
`ChainComplex A ℕ`. Additivity of `A` is read as a `Preadditive` structure and finite biproducts.
The category `A` is not assumed to be abelian. -/
def doldKanCorrespondence : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
    let DK : ChainComplex A ℕ ⥤ SimplicialObject A := AlgebraicTopology.DoldKan.Γ₀
    DK.Full ∧ DK.Faithful ∧ (IsIdempotentComplete A → DK.IsEquivalence)

end HASpec
