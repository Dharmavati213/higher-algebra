module

public import HASpec.Ch01.S01.S04.I003
import HigherAlgebra.Stable.Product
import HigherToposTheory.Chapter5.ProductColimits

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.1.4.3. A product of stable quasicategories is stable, and a
functor to it is exact exactly when all its components are. -/
theorem stableProduct : HASpec.stableProduct.{u} := by
  intro _ _ _ hC
  exact ⟨⟨HigherToposTheory.quasicategory_pi_of_factors fun _ => inferInstance,
    HigherAlgebra.Stable.IsStable.pi hC⟩, fun _ _ _ F => HigherAlgebra.Stable.isExact_pi_iff F⟩

end HABook
