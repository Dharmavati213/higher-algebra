module

public import HASpec.Ch02.S01.S01.I005
import HigherAlgebra.ColoredOperad.LaxBraidedOfHom

public section

open CategoryTheory MonoidalCategory

universe u v w

namespace HABook

open HigherAlgebra ColoredOperad IsOfSymmetricMonoidal ListTensor

-- The specification writes the iterated tensor product as a `List.foldr`, and `listTensor` is its
-- own recursive definition. The two are definitionally equal. The elaborator sees this only if it
-- unfolds the recursors. This option changes elaboration alone. The kernel checks the result as
-- usual.
set_option smartUnfolding false in
/-- Higher Algebra, Example 2.1.1.5. A symmetric monoidal category gives a colored operad, and the
symmetric monoidal structure can be recovered from it. -/
theorem symmetricMonoidalColoredOperad : HASpec.symmetricMonoidalColoredOperad.{u, v, w} := by
  refine ⟨fun C _ _ _ ↦ ?_, fun C _ _ _ Mul one comp κ h ↦ ?_,
    fun C D _ _ _ _ _ _ Mul one comp κ Mul' one' comp' κ' h h' F ↦ ?_⟩
  · let E := ofSymmetricMonoidal.{w} C
    have H := isOfSymmetricMonoidal_ofSymmetricMonoidal.{w} (C := C)
    exact ⟨_, E.one, E.comp, TensorOperation.homEquiv, ⟨E.comp_one, E.one_comp, E.assoc⟩,
      H.apply_swapAfter, H.one, H.comp⟩
  · let E : ColoredOperad C Mul := ⟨one, @comp, h.1.1, h.1.2.1, h.1.2.2⟩
    have H : IsOfSymmetricMonoidal E κ := ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    exact ⟨⟨unary_bijective κ, H.unary_id, H.comp_unary⟩,
      fun I _ a b hl X ↦
        H.isUniversal_and_existsUnique_iso hl X _ (whiskerLeftIso _ (ρ_ _)).isIso_hom,
      fun I _ hl X ↦ H.isUniversal_and_existsUnique_iso hl X (𝟙 (𝟙_ C)) (IsIso.id _),
      fun I _ l hl X ↦
        H.isUniversal_and_existsUnique_iso hl X (𝟙 (listTensor X l)) (IsIso.id _)⟩
  · let E : ColoredOperad C Mul := ⟨one, @comp, h.1.1, h.1.2.1, h.1.2.2⟩
    have H : IsOfSymmetricMonoidal E κ := ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    let E' : ColoredOperad D Mul' := ⟨one', @comp', h'.1.1, h'.1.2.1, h'.1.2.2⟩
    have H' : IsOfSymmetricMonoidal E' κ' := ⟨h'.2.1, h'.2.2.1, h'.2.2.2⟩
    refine ⟨fun L ↦ ?_, fun Φ hΦ ↦ ?_, fun L Φ hΦ _ ↦ ?_⟩
    · obtain ⟨Φ, ⟨h₁, h₂⟩, h₃⟩ := existsUnique_isHomOver H H' L
      exact ⟨Φ, ⟨⟨⟨h₁.isHom.one, h₁.isHom.comp⟩, h₁.unary⟩, h₂.apply⟩,
        fun Φ' hΦ' ↦ h₃ Φ' ⟨⟨⟨hΦ'.1.1.1, hΦ'.1.1.2⟩, hΦ'.1.2⟩, ⟨hΦ'.2⟩⟩⟩
    · obtain ⟨L, h₁, h₂⟩ := IsHomOver.existsUnique_isInducedBy (Φ := Φ)
        ⟨⟨hΦ.1.1, hΦ.1.2⟩, hΦ.2⟩ H H'
      exact ⟨L, h₁.apply, fun L' hL' ↦ h₂ L' ⟨hL'⟩⟩
    · exact IsInducedBy.bijective_iff (κ := κ) (κ' := κ') (L := L) ⟨hΦ⟩

end HABook
