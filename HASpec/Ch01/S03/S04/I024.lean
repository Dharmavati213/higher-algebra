module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.HomotopyColimitOpposite
public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory

universe w v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.4.24 (September 2017, p. 119).
The legs of the specified cocone encode the map from the ordinary colimit to its
cofibrant apex. Test the projective replacement comparison in the ambient model
category and the induced right cone in the localization at weak equivalences.
The two universe lifts put the index and the localized nerve in a common universe. -/
def modelHomotopyColimitRecognition : Prop :=
  ∀ (A : Type u) [Category.{v} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{w} A)
    (I : Type w) [SmallCategory I] (F : I ⥤ CofibrantObject A) (c : Cocone F)
    (D : SSet.{max u v}) [D.Quasicategory] (L : nerve (CofibrantObject A) ⟶ D),
    IsLocalizationAt (fun _ _ e =>
      WeakEquivalence (ComposableArrows.hom (C := CofibrantObject A) (n := 1) e.edge)) L →
    letI := hA.isLocallyPresentable
    let lifted : Cocone ((AsSmall.down (C := I) : AsSmall.{max u v} I ⥤ I) ⋙ F ⋙
        (AsSmall.up : CofibrantObject A ⥤ AsSmall.{w} (CofibrantObject A))) :=
      (AsSmall.up (C := CofibrantObject A)).mapCocone (c.whisker (AsSmall.down (C := I)))
    IsHomotopyColimit (CofibrantObject.ι.mapCocone c) ↔
      IsColimitDiagram (nerveCoconeDiagram lifted ≫
        (nerveAsSmallIso.{u, v, w} (CofibrantObject A)).inv ≫
        SSet.uliftFunctor.{w, max u v}.map L)

end HASpec
