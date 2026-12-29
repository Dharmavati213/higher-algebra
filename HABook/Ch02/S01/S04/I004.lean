module

public import HASpec.Ch02.S01.S04.I004
import HigherAlgebra.MarkedSimplicialSet.TensorEnrichment

public section

open CategoryTheory HigherAlgebra HigherAlgebra.MarkedOver
open HigherToposTheory (nerveEdge)
open scoped Simplicial

universe u

namespace HABook

/-- The edges of `N(Fin∗)` given by inert morphisms. -/
private def inertEdges : Set ((Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :=
  {e | ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i}

/-- Higher Algebra, Remark 2.1.4.4. The general results on marked simplicial sets over a base with
prescribed marked edges are applied to `N(Fin∗)` and the inert morphisms. -/
theorem preoperadTensor : HASpec.preoperadTensor.{u} :=
  ⟨isIso_tensorFst_point (T := inertEdges), isIso_tensorAssoc (T := inertEdges),
    mappingSpaceIso (T := inertEdges), fun _ _ ↦ mappingSpaceIso_eHomEquiv (T := inertEdges),
    mappingSpaceIso_eComp (T := inertEdges), isIso_curry_tensorFamily (T := inertEdges)⟩

end HABook
