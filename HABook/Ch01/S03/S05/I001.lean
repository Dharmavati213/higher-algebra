module

public import HASpec.Ch01.S03.S05.I001
import HigherAlgebra.GrothendieckAbelian.LocallyPresentable

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.GrothendieckAbelian

universe w v u

namespace HABook

/-- Higher Algebra, Definition 1.3.5.1, compared with Mathlib's `IsGrothendieckAbelian`. -/
theorem grothendieckAbelian : HASpec.grothendieckAbelian.{w, v, u} := by
  intro A _ _ presentable monomorphismsClosed
  have h : presentable ↔ IsLocallyPresentable.{w} A := (isLocallyPresentable_iff A).symm
  exact ⟨(and_congr_left' h).trans
    (isGrothendieckAbelian_iff_isLocallyPresentable_and_mono_map A).symm, h,
    (ab5OfSize_iff_mono_map A).symm⟩

end HABook
