module

public import HASpec.Ch02.S01.S01.I021
import HigherAlgebra.FinitePointed.InertFiberCard
import HigherAlgebra.Operad.OfArities
import HigherAlgebra.Operad.OfColoredOperad

public section

open CategoryTheory

universe u v w

namespace HABook

open HigherAlgebra ColoredOperad FinitePointed

/-- Higher Algebra, Example 2.1.1.21. The nerve of the category of operators of a colored operad is
an ∞-operad. The commutative, `𝔼₀` and trivial ∞-operads come from the operads with one color and
one operation in all arities, in the arities `0` and `1`, and in the arity `1`, and no other
operations. -/
theorem coloredOperadInfinityOperad : HASpec.coloredOperadInfinityOperad.{u, v, w} := by
  refine ⟨fun O Mul one comp h ↦ ?_, ?_, ⟨inferInstanceAs atMostOnePreimage.IsMultiplicative, ?_⟩,
    ⟨inferInstanceAs inert.IsMultiplicative, ?_⟩⟩
  · let C : ColoredOperad O Mul := ⟨one, @comp, h.1, h.2.1, h.2.2⟩
    exact ⟨Operators.category (C := C), fun A B ↦ Equiv.refl _, fun A ↦ rfl, fun A B D f g ↦ rfl,
      isInfinityOperad_nerveMap_projection.{u, v, w} C⟩
  · let C := ofArities.{u, v, max u v w} .true
    have := ofArities.isIso_nerveMap_projection.{u, v, w} .true fun _ ↦ trivial
    let e : nerve C.Operators ≅ FinitePointed.nerve := asIso (nerveMap C.projection)
    exact ⟨C.one, C.comp, ⟨C.comp_one, C.one_comp, C.assoc⟩, Operators.category (C := C),
      fun A B ↦ Equiv.refl _, fun A ↦ rfl, fun A B D f g ↦ rfl, e, rfl⟩
  · let C := ofArities.{u, v, max u v w} .le_one
    exact ⟨C.one, C.comp, ⟨C.comp_one, C.one_comp, C.assoc⟩, Operators.category (C := C),
      fun A B ↦ Equiv.refl _, fun A ↦ rfl, fun A B D f g ↦ rfl,
      ofArities.exists_iso_nerve_wideSubcategory.{u, v, w} .le_one atMostOnePreimage
        atMostOnePreimage_iff_card_fiber⟩
  · let C := ofArities.{u, v, max u v w} .eq_one
    exact ⟨C.one, C.comp, ⟨C.comp_one, C.one_comp, C.assoc⟩, Operators.category (C := C),
      fun A B ↦ Equiv.refl _, fun A ↦ rfl, fun A B D f g ↦ rfl,
      ofArities.exists_iso_nerve_wideSubcategory.{u, v, w} .eq_one inert
        isInert_iff_card_fiber⟩

end HABook
