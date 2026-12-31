module

public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import LeanFormalizations.Quasicategories.Isofibrations

/-!
# Restriction of an edge to its endpoints

An edge of a simplicial set `S` is a map `Δ[1] ⟶ S`. We compute its restriction to the two vertices
of `Δ[1]`, also after composition with the projection of a cylinder.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {S : SSet.{u}} {s t : S _⦋0⦌}

/-- An edge sends the vertex `0` to its source. -/
theorem const_zero_comp_edge (f : Edge s t) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.yonedaEquiv.symm f.edge = SSet.const s := by
  rw [← stdSimplex.δ_one_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq,
    SSet.yonedaEquiv_symm_zero]

/-- An edge sends the vertex `1` to its target. -/
theorem const_one_comp_edge (f : Edge s t) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.yonedaEquiv.symm f.edge = SSet.const t := by
  rw [← stdSimplex.δ_zero_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq,
    SSet.yonedaEquiv_symm_zero]

/-- The constant cylinder on an edge starts at the source of the edge. -/
@[reassoc]
theorem ι₀_snd_edge (f : Edge s t) (Z : SSet.{u}) :
    ι₀ ≫ snd Z (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm f.edge = SSet.const s := by
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Z), ← const_zero_comp_edge f, ι₀_snd_assoc,
    ← SSet.comp_const (stdSimplex.isTerminalObj₀.from Z), Category.assoc]

/-- The constant cylinder on an edge ends at the target of the edge. -/
@[reassoc]
theorem ι₁_snd_edge (f : Edge s t) (Z : SSet.{u}) :
    ι₁ ≫ snd Z (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm f.edge = SSet.const t := by
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Z), ← const_one_comp_edge f, ι₁_snd_assoc,
    ← SSet.comp_const (stdSimplex.isTerminalObj₀.from Z), Category.assoc]

end HigherAlgebra.Quasicategory
