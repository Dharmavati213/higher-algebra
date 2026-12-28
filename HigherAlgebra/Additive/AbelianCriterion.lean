module

public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Abelian categories through the coimage-image comparison

A preadditive category with finite products is abelian exactly when it has kernels and cokernels
and every comparison map from the coimage to the image is an isomorphism. The abelian structure
may carry another preadditive structure. This does not matter, because a category has at most one
structure of zero morphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HigherAlgebra.Additive

private abbrev Criterion (A : Type u) [Category.{v} A] [HasZeroMorphisms A] : Prop :=
  ∃ (_ : HasKernels A) (_ : HasCokernels A),
    ∀ (X Y : A) (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f)

private theorem criterion_of_eq {A : Type u} [Category.{v} A] {Z Z' : HasZeroMorphisms A}
    (e : Z = Z') (h : @Criterion A _ Z) : @Criterion A _ Z' := by
  subst e; exact h

/-- The coimage-image criterion for a preadditive category with finite products. -/
theorem nonempty_abelian_iff (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteProducts A] :
    Nonempty (Abelian A) ↔
      ∃ (_ : HasKernels A) (_ : HasCokernels A),
        ∀ (X Y : A) (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
  constructor
  · rintro ⟨I⟩
    exact criterion_of_eq
      (Z := @Preadditive.preadditiveHasZeroMorphisms A _ I.toPreadditive) (Subsingleton.elim _ _)
      ⟨I.has_kernels, I.has_cokernels, fun X Y f => inferInstance⟩
  · rintro ⟨_, _, h⟩
    have : ∀ {X Y : A} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := fun f => h _ _ f
    exact ⟨Abelian.ofCoimageImageComparisonIsIso⟩

end HigherAlgebra.Additive
