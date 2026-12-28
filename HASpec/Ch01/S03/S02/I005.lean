module

public import HigherToposTheory.Chapter5.CompactProjectiveObjects
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Yoneda

@[expose] public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory Opposite

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.2.5. Projective objects of an abelian category `A`.

The source claims that an object `P` is projective in the usual sense (Definition 1.3.2.4) if and
only if it is projective as an object of the ∞-category `N(A)` in the sense of HTT Definition
5.5.8.18. Here `N(A)` is the nerve and `IsProjectiveObject` is that definition: `N(A)` has geometric
realizations, and the functor to spaces that `P` corepresents commutes with them. Read in this way
the printed claim is false, and HTT Example 5.5.8.21, which the source cites, says so. The reason is
that the inclusion of sets into spaces does not commute with geometric realizations. The example
gives the correct claim, with values in sets. So the statement is the following.
* Colimits of simplicial objects exist in `A`. An object `P` is projective if and only if the
  functor `X ↦ (P ⟶ X)` from `A` to sets commutes with them. This is the corrected claim.
* `P` is projective in the sense of HTT Definition 5.5.8.18 if and only if it is a zero object.
* So one direction of the printed claim holds. The printed equivalence holds for all objects of `A`
  if and only if every projective object of `A` is zero. -/
def projectiveObjectsNerve : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    let Printed (P : A) : Prop := IsProjectiveObject (C := nerve A) (ComposableArrows.mk₀ P)
    HasColimitsOfShape SimplexCategoryᵒᵖ A ∧
    (∀ P : A, Projective P ↔
      PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P))) ∧
    (∀ P : A, Printed P ↔ IsZero P) ∧
    (∀ P : A, Printed P → Projective P) ∧
    ((∀ P : A, Projective P ↔ Printed P) ↔ ∀ P : A, Projective P → IsZero P)

end HASpec
