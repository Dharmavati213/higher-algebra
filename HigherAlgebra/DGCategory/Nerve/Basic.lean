module

public import HigherAlgebra.DGCategory.Nerve.Family
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The differential graded nerve

The coherent families of a differential graded category `D` form a simplicial set `D.nerve`, on
which monotone maps act by `D.pullback`.

Statements about the nerve often concern a simplicial set that is only identified with this one.
A `D.NerveModel` is a simplicial set with bijections from its simplices to the coherent families
that are compatible with the action of monotone maps. The later files state their results for all
models. The model `D.nerveModel` gives them for `D.nerve`.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k] {C : Type w} (D : DGCategory.{w, v} k C)

/-- The coherent families, which are the simplices of the nerve. -/
abbrev CoherentFamily (n : ℕ) : Type (max w v) :=
  {x : D.Family n // D.IsCoherent x}

/-- The differential graded nerve. -/
noncomputable def nerve : SSet.{max w v} where
  obj Δ := D.CoherentFamily Δ.unop.len
  map f := ↾fun x => ⟨D.pullback f.unop.toOrderHom x.1, x.2.pullback _⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (pullback_id _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (pullback_comp _ _ _)

/-- A simplicial set whose simplices and operators are identified with the coherent families of
`D` and the action of monotone maps on them. -/
structure NerveModel where
  /-- The simplicial set. -/
  toSSet : SSet.{max w v}
  /-- The coherent family of a simplex. -/
  equiv (n : ℕ) : toSSet _⦋n⦌ ≃ D.CoherentFamily n
  /-- The operators are given by the action of monotone maps. -/
  equiv_map (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : toSSet _⦋n⦌) :
    (equiv m (toSSet.map α.op s)).1 = D.pullback α.toOrderHom (equiv n s).1

/-- The differential graded nerve as a model. -/
noncomputable def nerveModel : D.NerveModel where
  toSSet := D.nerve
  equiv _ := Equiv.refl _
  equiv_map _ _ _ _ := rfl

end HigherAlgebra.DGCategory
