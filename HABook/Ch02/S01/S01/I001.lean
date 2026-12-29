module

public import HASpec.Ch02.S01.S01.I001
import HigherAlgebra.ColoredOperad.Fiberwise

public section

universe u v w

namespace HABook

open HigherAlgebra

/-- Higher Algebra, Definition 2.1.1.1, compared with the form that uses actual fibers. -/
theorem coloredOperad : HASpec.coloredOperad.{u, v, w} := by
  intro O Mul one Agree
  refine ⟨fun comp h ↦ ?_, fun relabel comp' h ↦ ?_⟩
  · let C : ColoredOperad O Mul := ⟨one, @comp, h.1, h.2.1, h.2.2⟩
    let L := C.toFiberwise
    exact ⟨@L.relabel, @L.comp, ⟨L.relabel_refl, L.relabel_trans, L.relabel_comp, L.comp_one,
      L.one_comp, L.assoc⟩, by intros; rfl, by intros; rfl⟩
  · let L : FiberwiseColoredOperad O Mul := ⟨one, @relabel, @comp', h.1, h.2.1, h.2.2.1,
      h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    let C := L.toColoredOperad
    have hC : C.toFiberwise = L := ColoredOperad.toFiberwise_toColoredOperad L
    have h₁ : @C.toFiberwise.relabel = @relabel := congrArg (fun L ↦ @L.relabel) hC
    have h₂ : @C.toFiberwise.comp = @comp' := congrArg (fun L ↦ @L.comp) hC
    refine ⟨C.comp, ⟨⟨C.comp_one, C.one_comp, C.assoc⟩, ?_, ?_⟩, ?_⟩
    · intro I I' _ _ σ X X' Y h φ
      rw [← h₁]
      rfl
    · intro I J _ _ f X Y Z φ ψ
      rw [← h₂]
      rfl
    · rintro comp ⟨h, h₃, h₄⟩
      let D : ColoredOperad O Mul := ⟨one, @comp, h.1, h.2.1, h.2.2⟩
      have hD : D.toFiberwise = L := by
        have h₅ : @D.toFiberwise.relabel = @relabel := by
          funext I I' _ _ σ X X' Y h φ
          exact (h₃ σ h φ).symm
        have h₆ : @D.toFiberwise.comp = @comp' := by
          funext I J _ _ f X Y Z φ ψ
          exact (h₄ f φ ψ).symm
        exact FiberwiseColoredOperad.ext rfl h₅ h₆
      exact congrArg (fun C ↦ @C.comp) (ColoredOperad.toFiberwise_bijective.1 (hD.trans hC.symm))

end HABook
