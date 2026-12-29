module

public import Mathlib.Algebra.Homology.CochainComplexMinus
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Chain complexes bounded on one side

A chain complex indexed by the integers is bounded below if its terms vanish in all sufficiently
negative degrees, and bounded above if they vanish in all sufficiently positive degrees. The
equivalence `n ↦ -n` between chain complexes and cochain complexes exchanges the two directions.
So it restricts to an equivalence from the bounded below chain complexes to the bounded above
cochain complexes `CochainComplex.Minus`, and from the bounded above chain complexes to the
bounded below cochain complexes `CochainComplex.Plus`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HigherAlgebra.Homology

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

variable (A) in
/-- The chain complexes whose terms vanish in all sufficiently negative degrees. -/
def boundedBelow : ObjectProperty (ChainComplex A ℤ) := fun M =>
  ∀ᶠ n : ℤ in Filter.atBot, IsZero (M.X n)

variable (A) in
/-- The chain complexes whose terms vanish in all sufficiently positive degrees. -/
def boundedAbove : ObjectProperty (ChainComplex A ℤ) := fun M =>
  ∀ᶠ n : ℤ in Filter.atTop, IsZero (M.X n)

/-- A chain complex is bounded below exactly when it vanishes below some degree. -/
theorem boundedBelow_iff (M : ChainComplex A ℤ) :
    boundedBelow A M ↔ ∃ a : ℤ, ∀ n < a, IsZero (M.X n) :=
  Filter.atBot_basis_Iio.eventually_iff.trans (by simp)

/-- A chain complex is bounded above exactly when it vanishes above some degree. -/
theorem boundedAbove_iff (M : ChainComplex A ℤ) :
    boundedAbove A M ↔ ∃ a : ℤ, ∀ n > a, IsZero (M.X n) :=
  Filter.atTop_basis_Ioi.eventually_iff.trans (by simp)

/-- The cochain complex attached to a chain complex is bounded above by `-a` exactly when the
chain complex vanishes below `a`. -/
theorem isStrictlyLE_cochainComplex_iff (M : ChainComplex A ℤ) (a : ℤ) :
    ((ChainComplex.cochainComplexEquivalence A).functor.obj M).IsStrictlyLE (-a) ↔
      ∀ n < a, IsZero (M.X n) := by
  rw [CochainComplex.isStrictlyLE_iff]
  refine ⟨fun h n hn => ?_, fun h n hn => h (-n) (by lia)⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, by lia⟩
  exact h m (by lia)

/-- The cochain complex attached to a chain complex is bounded below by `-a` exactly when the
chain complex vanishes above `a`. -/
theorem isStrictlyGE_cochainComplex_iff (M : ChainComplex A ℤ) (a : ℤ) :
    ((ChainComplex.cochainComplexEquivalence A).functor.obj M).IsStrictlyGE (-a) ↔
      ∀ n > a, IsZero (M.X n) := by
  rw [CochainComplex.isStrictlyGE_iff]
  refine ⟨fun h n hn => ?_, fun h n hn => h (-n) (by lia)⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, by lia⟩
  exact h m (by lia)

variable (A) in
/-- A chain complex is bounded below exactly when its cochain complex is bounded above. -/
theorem inverseImage_minus :
    (CochainComplex.minus A).inverseImage (ChainComplex.cochainComplexEquivalence A).functor =
      boundedBelow A := by
  ext M
  rw [boundedBelow_iff]
  refine Iff.trans ⟨?_, ?_⟩ (exists_congr (isStrictlyLE_cochainComplex_iff M))
  · rintro ⟨a, ha⟩
    exact ⟨-a, by rwa [neg_neg]⟩
  · rintro ⟨a, ha⟩
    exact ⟨-a, ha⟩

variable (A) in
/-- A chain complex is bounded above exactly when its cochain complex is bounded below. -/
theorem inverseImage_plus :
    (CochainComplex.plus A).inverseImage (ChainComplex.cochainComplexEquivalence A).functor =
      boundedAbove A := by
  ext M
  rw [boundedAbove_iff]
  refine Iff.trans ⟨?_, ?_⟩ (exists_congr (isStrictlyGE_cochainComplex_iff M))
  · rintro ⟨a, ha⟩
    exact ⟨-a, by rwa [neg_neg]⟩
  · rintro ⟨a, ha⟩
    exact ⟨-a, ha⟩

variable (A) in
/-- Bounded below chain complexes are equivalent to bounded above cochain complexes, by the
equivalence `ChainComplex.cochainComplexEquivalence` on the underlying complexes. -/
def boundedBelowEquivalence : (boundedBelow A).FullSubcategory ≌ CochainComplex.Minus A :=
  (ChainComplex.cochainComplexEquivalence A).congrFullSubcategory (inverseImage_minus A)

variable (A) in
/-- Bounded above chain complexes are equivalent to bounded below cochain complexes, by the
equivalence `ChainComplex.cochainComplexEquivalence` on the underlying complexes. -/
def boundedAboveEquivalence : (boundedAbove A).FullSubcategory ≌ CochainComplex.Plus A :=
  (ChainComplex.cochainComplexEquivalence A).congrFullSubcategory (inverseImage_plus A)

end HigherAlgebra.Homology
