module

public import HASpec.Ch01.S03.S05.I007
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

public section

open CategoryTheory

universe w v u

namespace HABook

/-- Higher Algebra, Corollary 1.3.5.7. Mathlib proves that a Grothendieck abelian category has
enough injective objects. -/
theorem enoughInjectives : HASpec.enoughInjectives.{w, v, u} := by
  intro A _ _ _ M
  have := IsGrothendieckAbelian.enoughInjectives.{w} (C := A)
  exact ⟨Injective.under M, Injective.ι M, inferInstance, inferInstance⟩

end HABook
