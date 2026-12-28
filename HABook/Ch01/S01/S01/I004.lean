module

public import HASpec.Ch01.S01.S01.I004
import HigherAlgebra.Limits.SquareComparison

public section

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Definition 1.1.1.4. The vertex 01 of the square is the source of one leg of the
cospan and the target of one leg of the span. Adding the condition that it is zero to the pullback
and pushout tests gives the two sequence tests. -/
theorem triangleSequences : HASpec.triangleSequences.{u} := by
  intro C _ _ σ triangle s cone cocone
  obtain ⟨hpull, hpush, hcone, hcocone⟩ := HigherAlgebra.Limits.squareComparison σ
  have e₁ : cone.1.app (op ⦋0⦌) (SSet.horn.const 0 2 1 (op ⦋0⦌)) =
      σ.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
    refine Eq.trans (congrArg _ ?_) hcone
    apply Subtype.ext; ext i; fin_cases i; rfl
  have e₂ : cocone.1.app (op ⦋0⦌) (SSet.horn.const 0 0 2 (op ⦋0⦌)) =
      σ.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
    refine Eq.trans (congrArg _ ?_) hcocone
    apply Subtype.ext; ext i; fin_cases i; rfl
  refine ⟨by rw [e₁], by rw [e₂], ?_, ?_⟩
  · unfold LeanFormalizations.Quasicategories.IsFiberSquare
    rw [e₁]
    exact and_congr_right fun _ => hpull
  · unfold LeanFormalizations.Quasicategories.IsCofiberSquare
    rw [e₂]
    exact and_congr_right fun _ => hpush

end HABook
