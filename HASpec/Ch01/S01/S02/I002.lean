module

public import Mathlib.CategoryTheory.Abelian.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.1.2.2. An additive category is abelian in the sense of Mathlib exactly
when every morphism has a kernel and a cokernel and the canonical map from the cokernel of its
kernel to the kernel of its cokernel is an isomorphism. -/
def abelianCategory : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteProducts A],
    Nonempty (Abelian A) ↔
      ∃ (_ : HasKernels A) (_ : HasCokernels A),
        ∀ (X Y : A) (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f)

end HASpec
