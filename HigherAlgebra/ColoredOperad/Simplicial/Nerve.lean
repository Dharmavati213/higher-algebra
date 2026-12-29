module

public import HigherAlgebra.ColoredOperad.Simplicial.Operators
public import HigherAlgebra.SimplicialCategory.NerveToOrdinary

/-!
# The operadic nerve

The operadic nerve of a simplicial colored operad `S` is the homotopy coherent nerve of its
simplicial category of operators. This file defines the nerve and its projection to the nerve of
finite pointed sets.

The simplicial category of operators has a functor `S.forget` to finite pointed sets, regarded as a
simplicial category with constant mapping spaces. It gives the projection
`S.operadicNerveProjection`. The projection sends an edge to its underlying map of finite pointed
sets, and it is the only map with this property.
-/

@[expose] public section

open CategoryTheory HigherToposTheory MonoidalCategory Opposite
open scoped Simplicial

universe u v

namespace HigherAlgebra

namespace SimplicialColoredOperad

variable {O : Type u} {Mul : ∀ (I : Type (max u v)) [Finite I], (I → O) → O → SSet.{v}}
  (S : SimplicialColoredOperad O Mul)

/-- The simplicial category of operators as an object of the category of simplicial categories. -/
noncomputable abbrev operators : SmallSimplicialCategory.{max u v} :=
  EnrichedCat.of SSet S.Operators

/-- The simplicial functor from the category of operators to finite pointed sets. -/
noncomputable abbrev forget :
    S.operators ⟶ discreteSimplicialCategory (Cat.of FinitePointed.{max u v}) where
  obj A := A.1
  map A B :=
    { app _ := ↾Sigma.fst
      naturality _ _ s := ConcreteCategory.hom_ext _ _ fun p ↦
        (discreteSimplicialHom_restrict (C := Cat.of FinitePointed.{max u v})
          (x := A.1) (y := B.1) s p.1).symm }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The operadic nerve of a simplicial colored operad. -/
noncomputable abbrev operadicNerve : SSet.{max u v} := simplicialNerveFunctor.obj S.operators

/-- The projection from the operadic nerve to the nerve of finite pointed sets. -/
noncomputable abbrev operadicNerveProjection : S.operadicNerve ⟶ FinitePointed.nerve.{max u v} :=
  CoherentNerve.toNerve S.forget

/-- The projection sends an edge to its underlying map of finite pointed sets. -/
theorem operadicNerveProjection_app_one (s : S.operadicNerve _⦋1⦌) :
    S.operadicNerveProjection.app _ s =
      ComposableArrows.mk₁ (CoherentNerve.arrow (C := S.operators) s 0 1 (by decide)).1 :=
  CoherentNerve.toNerve_app_one S.forget s

/-- The projection is the only map that sends each edge to its underlying map of finite pointed
sets. -/
theorem eq_operadicNerveProjection_iff (q : S.operadicNerve ⟶ FinitePointed.nerve.{max u v}) :
    q = S.operadicNerveProjection ↔ ∀ s : S.operadicNerve _⦋1⦌, q.app _ s =
      ComposableArrows.mk₁ (CoherentNerve.arrow (C := S.operators) s 0 1 (by decide)).1 :=
  CoherentNerve.eq_toNerve_iff S.forget q

end SimplicialColoredOperad

end HigherAlgebra
