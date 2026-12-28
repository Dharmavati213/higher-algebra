module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.2.15. Let `f : M ⟶ M'` be a map of chain complexes and let `Q` be a
chain complex. In each of two situations the hypothesis of Corollary 1.3.2.14 holds. That is, for
all integers `p < q` composition with `f.f p` is a surjection from the maps `M'.X p ⟶ Q.X q` to the
maps `M.X p ⟶ Q.X q`.
* First situation. The category is additive and `f` is degreewise split. This means that each map
  `f.f p` has a left inverse `r`. No compatibility of the `r` with the differentials is asked.
* Second situation. The category is abelian, each map `f.f p` is a monomorphism and each object
  `Q.X q` is injective.

Chain complexes are indexed by all integers. Additivity of `A` is read as a `Preadditive` structure
and finite biproducts. In both situations Corollary 1.3.2.14 then gives a Kan fibration of mapping
spaces. The remark does not claim more than the hypothesis, so the fibration is not repeated. -/
def mappingSpaceFibrationCases : Prop :=
  (∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]
      (M M' Q : ChainComplex A ℤ) (f : M ⟶ M'),
    (∀ p : ℤ, ∃ r : M'.X p ⟶ M.X p, f.f p ≫ r = 𝟙 (M.X p)) →
      ∀ p q : ℤ, p < q → Function.Surjective fun g : M'.X p ⟶ Q.X q => f.f p ≫ g) ∧
  ∀ (A : Type u) [Category.{v} A] [Abelian A] (M M' Q : ChainComplex A ℤ) (f : M ⟶ M'),
    (∀ p : ℤ, Mono (f.f p)) → (∀ q : ℤ, Injective (Q.X q)) →
      ∀ p q : ℤ, p < q → Function.Surjective fun g : M'.X p ⟶ Q.X q => f.f p ≫ g

end HASpec
