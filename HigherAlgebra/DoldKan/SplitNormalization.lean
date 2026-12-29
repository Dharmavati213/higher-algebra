module

public import HigherAlgebra.DoldKan.Normalization
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject

/-!
# The normalized complex of a split simplicial object

The nondegenerate part of a split simplicial object `X` in a preadditive category is a chain
complex. It is a normalization of `X`. Two normalizations are isomorphic, so for every
normalization `L` of `X` the nondegenerate simplices of degree `n`, included in `X _⦋n⦌` and
projected to `L.X n`, give an isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SimplicialObject
open AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial DoldKan

universe v u

namespace HigherAlgebra.DoldKan.Normalization

variable {C : Type u} [Category.{v} C] [Preadditive C] {X : SimplicialObject C}

/-- The complex of nondegenerate simplices of a split simplicial object is a normalization. -/
@[simps i r]
noncomputable def ofSplitting (t : Splitting X) : Normalization X t.nondegComplex where
  i := t.fromNondegComplex
  r := t.toNondegComplex
  r_i := t.toNondegComplex_fromNondegComplex

/-- For a split simplicial object `X`, the projection to a normalization of `X` restricts to an
isomorphism on the nondegenerate simplices. -/
theorem isIso_ι_comp_r_f {L : ChainComplex C ℕ} (s : Normalization X L) (t : Splitting X)
    (n : ℕ) : IsIso (t.ι n ≫ s.r.f n) := by
  have h : ((ofSplitting t).iso s).hom.f n = t.ι n ≫ s.r.f n := by
    refine (congrArg (· ≫ s.r.f n) (t.fromNondegComplex_f n)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (t.ι n ≫ ·) (HomologicalComplex.congr_hom s.PInfty_r n)
  rw [← h]
  exact inferInstanceAs
    (IsIso ((HomologicalComplex.eval C _ n).mapIso ((ofSplitting t).iso s)).hom)

end HigherAlgebra.DoldKan.Normalization
