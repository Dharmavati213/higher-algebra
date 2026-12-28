module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion

@[expose] public section

open CategoryTheory SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsLocalizationEndofunctor essentialImageSubcategory toEssentialImage)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 2.2.1.11. Let `p : C ⟶ D` be a coCartesian fibration of ∞-categories, and
let `L : C ⟶ C` and `L' : D ⟶ D` be localization functors. `LC` and `L'D` are the full subcategories
of `C` and `D` on the essential images of `L` and `L'`. They contain every object that is equivalent
to a value of the functor. Assume the following.

* (i) `p` restricts to a functor `p' : LC ⟶ L'D`. The equation says that `p'` followed by the
  inclusion of `L'D` in `D` is the restriction of `p` to `LC`. There is at most one such `p'`, and
  there is one exactly when `p` sends `LC` into `L'D`.
* (ii) If `L` sends an edge `f` of `C` to an equivalence, then `L'` sends `p f` to an equivalence.

Then the following hold.

1. Regard `L` as a functor `C ⟶ LC`. This is `toEssentialImage L`, and its composite with the
   inclusion of `LC` in `C` is `L`. It sends every `p`-coCartesian edge of `C` to a `p'`-coCartesian
   edge of `LC`.
2. `p'` is a coCartesian fibration. This includes that `p'` is an inner fibration.

A localization functor `C ⟶ C` is meant in the sense of HTT 5.2.7. It is equivalent to a left
adjoint followed by its fully faithful right adjoint. This is `IsLocalizationEndofunctor`, and by
HTT 5.2.7.4 it includes the condition that `L` is left adjoint to the inclusion of its essential
image. No comparison between `L' p` and `p L` is assumed. The edge `L f` lies over `p (L f)`, which
need not be `L' (p f)`. -/
def localizationCocartesianFibration : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D), IsCocartesianFibration p →
    ∀ (L : C ⟶ C) (L' : D ⟶ D), IsLocalizationEndofunctor L → IsLocalizationEndofunctor L' →
      let LC : C.Subcomplex := essentialImageSubcategory L
      let L'D : D.Subcomplex := essentialImageSubcategory L'
      ∀ p' : (LC : SSet.{u}) ⟶ L'D, p' ≫ L'D.ι = LC.ι ≫ p →
        (∀ f : (Δ[1] : SSet.{u}) ⟶ C,
          IsEquivalenceEdge (f ≫ L) → IsEquivalenceEdge ((f ≫ p) ≫ L')) →
        (∀ f : (Δ[1] : SSet.{u}) ⟶ C,
          IsCocartesianEdge p f → IsCocartesianEdge p' (f ≫ toEssentialImage L)) ∧
        IsCocartesianFibration p'

end HASpec
