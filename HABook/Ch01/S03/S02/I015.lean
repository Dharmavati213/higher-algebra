module

public import HASpec.Ch01.S03.S02.I015

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HABook

/-- Higher Algebra, Remark 1.3.2.15. If `f.f p` has a left inverse, compose with it. If `f.f p` is
a monomorphism and `Q.X q` is injective, use the extension property of injective objects. -/
theorem mappingSpaceFibrationCases : HASpec.mappingSpaceFibrationCases.{v, u} := by
  refine ⟨fun A _ _ _ M M' Q f h p q _ g => ?_, fun A _ _ M M' Q f _ _ p q _ g =>
    ⟨Injective.factorThru g (f.f p), Injective.comp_factorThru g (f.f p)⟩⟩
  obtain ⟨r, hr⟩ := h p
  exact ⟨r ≫ g, by simp only [← Category.assoc, hr, Category.id_comp]⟩

end HABook
