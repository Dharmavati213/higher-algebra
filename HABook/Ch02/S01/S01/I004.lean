module

public import HASpec.Ch02.S01.S01.I004
import HigherAlgebra.ColoredOperad.OfCategory

public section

open CategoryTheory

universe u v w

namespace HABook

open HigherAlgebra ColoredOperad

/-- Higher Algebra, Remark 2.1.1.4. The colored operad of a category has a universal property. -/
theorem categoryAsColoredOperad : HASpec.categoryAsColoredOperad.{u, v, w} := by
  refine ⟨fun A _ ↦ ?_, ?_, ?_, ?_⟩
  · let E := ofCategory.{u, v, w} A
    have h := isOfCategory_ofCategory.{u, v, w} A
    exact ⟨_, E.one, E.comp, UnaryOperation.homEquiv, ⟨E.comp_one, E.one_comp, E.assoc⟩,
      h.isEmpty, h.one, h.comp⟩
  · intro A _ Mul one comp κ h O Mul' one' comp' h' F IsFunctor
    let E : ColoredOperad A Mul := ⟨one, @comp, h.1.1, h.1.2.1, h.1.2.2⟩
    let P : ColoredOperad O Mul' := ⟨one', @comp', h'.1, h'.2.1, h'.2.2⟩
    have hE : IsOfCategory E κ := ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    refine ⟨fun Φ hΦ ↦ ?_, fun G hG ↦ ?_⟩
    · let G : A ⥤ P.Underlying := hE.unit ⋙ IsHom.functor (C := E) (D := P) (Φ := Φ) ⟨hΦ.1, hΦ.2⟩
      exact ⟨G.map_id, G.map_comp⟩
    · obtain ⟨Φ, ⟨h₁, h₂⟩, h₃⟩ := hE.existsUnique_isHom P
        { obj := F, map := G, map_id := hG.1, map_comp := hG.2 }
      exact ⟨Φ, ⟨⟨h₁.one, h₁.comp⟩, h₂⟩, fun Φ' h' ↦ h₃ Φ' ⟨⟨h'.1.1, h'.1.2⟩, h'.2⟩⟩
  · intro A B _ _ Mul one comp κ Mul' one' comp' κ' h h'
    let E : ColoredOperad A Mul := ⟨one, @comp, h.1.1, h.1.2.1, h.1.2.2⟩
    let E' : ColoredOperad B Mul' := ⟨one', @comp', h'.1.1, h'.1.2.1, h'.1.2.2⟩
    have hE : IsOfCategory E κ := ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    have hE' : IsOfCategory E' κ' := ⟨h'.2.1, h'.2.2.1, h'.2.2.2⟩
    refine ⟨fun G ↦ ?_, fun F Φ hΦ ↦ ?_⟩
    · obtain ⟨Φ, ⟨h₁, h₂⟩, h₃⟩ := hE.existsUnique_isHom E' (G ⋙ hE'.unit)
      exact ⟨Φ, ⟨⟨h₁.one, h₁.comp⟩, h₂⟩, fun Φ' h' ↦ h₃ Φ' ⟨⟨h'.1.1, h'.1.2⟩, h'.2⟩⟩
    · exact ⟨hE.unit ⋙ IsHom.functor (C := E) (D := E') (Φ := Φ) ⟨hΦ.1, hΦ.2⟩ ⋙ hE'.counit, rfl⟩
  · intro O Mul one comp h
    let P : ColoredOperad O Mul := ⟨one, @comp, h.1, h.2.1, h.2.2⟩
    constructor
    · intro hO
      have hP := P.isOfCategory_underlying hO
      exact ⟨P.Underlying, inferInstance, Mul, one, @comp, P.unaryEquiv,
        ⟨h, hP.isEmpty, hP.one, hP.comp⟩, Equiv.refl O, fun φ ↦ φ,
        ⟨fun _ ↦ rfl, by intros; rfl⟩, fun _ _ _ _ ↦ Function.bijective_id⟩
    · rintro ⟨A, _, Mul', one', comp', κ, hκ, F, Φ, hΦ, hb⟩ I _ X Y hI
      have := hκ.2.1 I (fun i ↦ F.symm (X i)) (F.symm Y) hI
      have := (Equiv.ofBijective _ (hb I (fun i ↦ F.symm (X i)) (F.symm Y))).symm.isEmpty
      simpa using this

end HABook
