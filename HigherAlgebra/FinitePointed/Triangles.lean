module

public import HigherAlgebra.FinitePointed.Zero
public import HigherAlgebra.FinitePointed.Pullback
public import HigherAlgebra.FinitePointed.Pushout
public import HigherAlgebra.FinitePointed.Square
public import HigherToposTheory.Chapter6.SquareShapeCharts

/-!
# Two tests for triangles in the nerve of finite pointed sets

The first square has a zero lower-left corner and separates the two universal
properties. The second detects a transposition of the two off-diagonal vertices.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

namespace HigherAlgebra.FinitePointed

/-- A fiber sequence in a pointed category need not be a cofiber sequence. -/
theorem triangleTests :
    IsPointed nerve.{u} ∧
    IsZero nerve (triangleSquare.{u}.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
    IsPullbackSquare triangleSquare.{u} ∧ ¬ IsPushoutSquare triangleSquare.{u} := by
  refine ⟨⟨zeroVertex, zero_isZero⟩, ?_, triangle_isPullback, triangle_not_isPushout⟩
  rw [squareShapeVertex, triangleSquare_01]
  exact zero_isZero

/-- A zero upper-right vertex alone does not give a triangle. -/
theorem wrongCorner :
    IsZero nerve (wrongCornerSquare.{u}.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
    ¬ IsZero nerve (wrongCornerSquare.{u}.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
  simp only [squareShapeVertex, wrongCornerSquare_10, wrongCornerSquare_01]
  exact ⟨zero_isZero, one_not_isZero⟩

end HigherAlgebra.FinitePointed
