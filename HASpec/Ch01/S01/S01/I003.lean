module

public import LeanFormalizations.Quasicategories.WeakContractibility
public import LeanFormalizations.Quasicategories.ZeroEdges
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

open CategoryTheory LeanFormalizations.Quasicategories SSet.HomotopyCategory
open scoped Simplicial MonoidalCategory

universe u

/-- Higher Algebra, Remark 1.1.1.3. All composition triangles through the
specified zero vertex represent the same morphism in the homotopy category. -/
@[expose] public def HASpec.zeroMorphism : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (z : C _⦋0⦌), IsZero C z →
    ∀ x y : C _⦋0⦌,
      IsWeaklyContractible (rightMappingSpace x z ⊗ rightMappingSpace z y) ∧
      ∃! f : mk x ⟶ mk y, ∀ t : ZeroEdgeFactorization x z y,
        homMk t.edge = f ∧ homMk t.toZero ≫ homMk t.fromZero = f
