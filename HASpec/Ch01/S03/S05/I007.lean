module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

@[expose] public section

open CategoryTheory

universe w v u

namespace HASpec

/-- Higher Algebra, Corollary 1.3.5.7. A Grothendieck abelian category has enough injective
objects: every object `M` admits a monomorphism to an injective object `Q`.

`IsGrothendieckAbelian.{w} A` is Mathlib's form of Definition 1.3.5.1, with *small* read in the
universe `w`. -/
def enoughInjectives : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A] (M : A),
    ∃ (Q : A) (i : M ⟶ Q), Injective Q ∧ Mono i

end HASpec
