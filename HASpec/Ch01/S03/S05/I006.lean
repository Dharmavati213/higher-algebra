module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe w v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.5.6. Let `A` be a Grothendieck abelian category and let `M` be
a chain complex with values in `A`.
* If `M` is fibrant, then every `M.X n` is an injective object.
* If every `M.X n` is injective and `M.X n` is zero for all large `n`, then `M` is fibrant.

Fibrant refers to the model structure of Proposition 1.3.5.3. That proposition is not used here.
Only its description of the three classes of maps enters. A trivial cofibration is a
quasi-isomorphism that is a monomorphism in each degree. A fibration is a map with the right
lifting property for all trivial cofibrations. The complex `M` is fibrant if `M ⟶ 0` is a
fibration.

Chain complexes are indexed by all integers and their differentials lower the degree by one, so
the second half concerns complexes that vanish in high degrees. -/
def fibrantComplexes : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
    (M : ChainComplex A ℤ),
    let trivialCofibrations : MorphismProperty (ChainComplex A ℤ) :=
      fun _ _ i => (∀ k : ℤ, Mono (i.f k)) ∧ QuasiIso i
    let fibrant : Prop := trivialCofibrations.rlp (0 : M ⟶ 0)
    (fibrant → ∀ n : ℤ, Injective (M.X n)) ∧
      ((∀ n : ℤ, Injective (M.X n)) → (∃ N : ℤ, ∀ n > N, IsZero (M.X n)) → fibrant)

end HASpec
