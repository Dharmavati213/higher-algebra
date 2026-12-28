module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.5.5. Let `A` be a Grothendieck abelian category and let `J` be a
small filtered category.
* The weak equivalences of chain complexes with values in `A`, which are the quasi-isomorphisms,
  are closed under colimits of shape `J`. This is read in the category of arrows: a natural
  transformation between two diagrams of shape `J` that is a quasi-isomorphism at each index
  induces a quasi-isomorphism between the colimits.
* The reason given in the source is a second clause. In each degree the homology functor preserves
  colimits of shape `J`.

Chain complexes are indexed by all integers and their differentials lower the degree by one.
*Small* refers to the universe `w` for which `A` is a Grothendieck abelian category. -/
def filteredColimitQuasiIso : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
    (J : Type w) [SmallCategory J] [IsFiltered J],
    (∀ (F G : J ⥤ ChainComplex A ℤ) (α : F ⟶ G) (c : Cocone F) (d : Cocone G)
        (hc : IsColimit c) (_ : IsColimit d),
      (∀ j, QuasiIso (α.app j)) → QuasiIso (hc.map d α)) ∧
    ∀ n : ℤ, PreservesColimitsOfShape J
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℤ) n)

end HASpec
