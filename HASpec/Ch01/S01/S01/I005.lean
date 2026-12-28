module

public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing (triangle10 triangle01)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.1.1.5. In a pointed quasicategory a triangle, that is a square with a
zero object at the vertex 01, amounts to two 2-simplices with the same long edge `h`. The one through
10 exhibits `h` as a composite of `f` and `g`. The one through 01 factors `h` through the zero
object, which the source views as a nullhomotopy of `h`. Every triangle restricts to such data, and
all such data come from exactly one triangle. -/
@[expose] public def HASpec.triangleData : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    let vertex (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
      σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)
    (∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      ∃ (f : Edge (vertex σ 0 0) (vertex σ 1 0)) (g : Edge (vertex σ 1 0) (vertex σ 1 1))
        (h : Edge (vertex σ 0 0) (vertex σ 1 1))
        (a : Edge (vertex σ 0 0) (vertex σ 0 1)) (b : Edge (vertex σ 0 1) (vertex σ 1 1))
        (s : Edge.CompStruct f g h) (t : Edge.CompStruct a b h),
        triangle10 ≫ σ = yonedaEquiv.symm s.simplex ∧
        triangle01 ≫ σ = yonedaEquiv.symm t.simplex) ∧
    (∀ {x y z o : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
      {a : Edge x o} {b : Edge o z}, IsZero C o →
      ∀ (s : Edge.CompStruct f g h) (t : Edge.CompStruct a b h),
        ∃! σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, vertex σ 0 1 = o ∧
          triangle10 ≫ σ = yonedaEquiv.symm s.simplex ∧
          triangle01 ≫ σ = yonedaEquiv.symm t.simplex)
