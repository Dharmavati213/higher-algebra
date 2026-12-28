module

public import HigherAlgebra.FinitePointed.Defs
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex

/-!
# Two coherent squares in the nerve of finite pointed sets

The first coordinate increases to the right, the second downwards. We take the
nerve of each whole grid so the two triangles have the same diagonal.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.FinitePointed

/-- The common right and bottom leg of the triangle square. -/
def triangleLeg : obj.{u} 0 ⟶ obj 1 := ⟨fun _ => none, rfl⟩


/-- Send every strict comparison to the constant pointed map. -/
def gridDiagram (point : ULift.{u} (Fin 2 × Fin 2) → FinitePointed.{u}) :
    ULift.{u} (Fin 2 × Fin 2) ⥤ FinitePointed.{u} where
  obj := point
  map {i j} _ := if h : i = j then eqToHom (congrArg point h) else ⟨fun _ => none, rfl⟩
  map_id i := by simp
  map_comp {i j k} f g := by
    by_cases e : i = j
    · subst j
      simp
    by_cases d : j = k
    · subst k
      simp
    have n : i ≠ k := by
      rintro rfl
      exact e (le_antisymm (leOfHom f) (leOfHom g))
    rw [dite_eq_right n, dite_eq_right e, dite_eq_right d]
    rfl

/-- Only the lower right corner has a non-basepoint element. -/
def triangleDiagram : ULift.{u} (Fin 2 × Fin 2) ⥤ FinitePointed.{u} :=
  gridDiagram fun i => if i.down = (1, 1) then obj 1 else obj 0

/-- Only the upper right corner is zero. -/
def wrongCornerDiagram : ULift.{u} (Fin 2 × Fin 2) ⥤ FinitePointed.{u} :=
  gridDiagram fun i => if i.down = (1, 0) then obj 0 else obj 1

/-- The coherent square with three zero corners and common leg to ⟨1⟩. -/
noncomputable def triangleSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
  (prodStdSimplex.isoNerve 1 1).hom ≫ nerveMap triangleDiagram

/-- A zero at 10 alone does not supply the required zero at 01. -/
noncomputable def wrongCornerSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
  (prodStdSimplex.isoNerve 1 1).hom ≫ nerveMap wrongCornerDiagram

theorem triangleSquare_00 :
    triangleSquare.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) =
      nerveEquiv.symm (obj 0) := by
  apply nerveEquiv.injective
  rfl

theorem triangleSquare_10 :
    triangleSquare.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
      nerveEquiv.symm (obj 0) := by
  apply nerveEquiv.injective
  rfl

theorem triangleSquare_01 :
    triangleSquare.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
      nerveEquiv.symm (obj 0) := by
  apply nerveEquiv.injective
  rfl

theorem triangleSquare_11 :
    triangleSquare.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) =
      nerveEquiv.symm (obj 1) := by
  apply nerveEquiv.injective
  rfl

theorem wrongCornerSquare_00 :
    wrongCornerSquare.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) =
      nerveEquiv.symm (obj 1) := by
  apply nerveEquiv.injective
  rfl

theorem wrongCornerSquare_10 :
    wrongCornerSquare.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
      nerveEquiv.symm (obj 0) := by
  apply nerveEquiv.injective
  rfl

theorem wrongCornerSquare_01 :
    wrongCornerSquare.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
      nerveEquiv.symm (obj 1) := by
  apply nerveEquiv.injective
  rfl

theorem wrongCornerSquare_11 :
    wrongCornerSquare.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) =
      nerveEquiv.symm (obj 1) := by
  apply nerveEquiv.injective
  rfl

end HigherAlgebra.FinitePointed
