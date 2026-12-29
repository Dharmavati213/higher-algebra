module

public import HASpec.Ch02.S01.S01.I006
import HigherAlgebra.ColoredOperad.SingleColor

public section

universe u v w

namespace HABook

open HigherAlgebra ColoredOperad

/-- Higher Algebra, Example 2.1.1.6. An operad with a single color is determined by its `n`-ary
operations, the actions of the symmetric groups and the substitution maps. -/
theorem singleColorOperad : HASpec.singleColorOperad.{u, v, w} := by
  refine ⟨fun O Mul one comp h c _ n φ ↦ ?_, ?_⟩
  · let C : ColoredOperad O Mul := ⟨one, @comp, h.1, h.2.1, h.2.2⟩
    exact ⟨C.permAct_one φ, fun σ τ ↦ C.permAct_mul σ τ φ⟩
  · intro O O' Mul one comp Mul' one' comp' h h' c c' hc _ θ hact hsub
    let C : ColoredOperad O Mul := ⟨one, @comp, h.1, h.2.1, h.2.2⟩
    let D : ColoredOperad O' Mul' := ⟨one', @comp', h'.1, h'.2.1, h'.2.2⟩
    have H : IsEndOpEquiv C D c c' θ := ⟨hact, hsub⟩
    obtain ⟨Φ, ⟨h₁, h₂⟩, h₃⟩ := H.existsUnique_isHom hc
    exact ⟨⟨Φ, ⟨⟨h₁.one, h₁.comp⟩, h₂⟩, fun Φ' h' ↦ h₃ Φ' ⟨⟨h'.1.1, h'.1.2⟩, h'.2⟩⟩,
      fun Φ' h' ↦ IsEndOpEquiv.bijective_of_isHom (C := C) (D := D) hc ⟨h'.1.1, h'.1.2⟩ h'.2⟩

end HABook
