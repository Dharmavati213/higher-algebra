module

public import HigherToposTheory.Chapter6.FunctorFamilies
import HigherAlgebra.Quasicategories.PrecompositionFamilies

/-!
# Exchange of the variables of a functor

A map `A ⟶ Fun(B, D)` is the same as a map `B ⟶ Fun(A, D)` (`swapFamily`). We define this
correspondence as a map `exchangeVariables` from `Fun(A, Fun(B, D))` to `Fun(B, Fun(A, D))`, so that
it also applies to arrows between functors.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
  HigherToposTheory
open HigherToposTheory.SliceClassification (swapFamily)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable (A B D : SSet.{u})

/-- The map that exchanges the variables of a functor of two variables. -/
noncomputable def exchangeVariables :
    (ihom A).obj ((ihom B).obj D) ⟶ (ihom B).obj ((ihom A).obj D) :=
  curry (curry ((α_ _ _ _).inv ≫ (β_ A B).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    B ◁ (ihom.ev A).app _ ≫ (ihom.ev B).app D))

variable {A B D}

/-- The value of `exchangeVariables` at a vertex of `B`. -/
theorem exchangeVariables_evalAtVertex (b : B _⦋0⦌) :
    exchangeVariables A B D ≫ evalAtVertex b _ = (ihom A).map (evalAtVertex b D) := by
  apply uncurry_injective
  rw [comp_evalAtVertex, exchangeVariables, uncurry_natural_left, uncurry_curry, uncurry_curry,
    uncurry_ihom_map]
  rfl

/-- The map `exchangeVariables` sends a functor to the functor with exchanged variables. -/
theorem exchangeVariables_app (F : A ⟶ (ihom B).obj D) :
    (exchangeVariables A B D).app (op ⦋0⦌) (functionSpaceVertexEquiv A _ F) =
      functionSpaceVertexEquiv B _ (swapFamily F) := by
  rw [← yonedaEquiv_curry_fst, ← yonedaEquiv_curry_fst]
  refine (yonedaEquiv_comp _ _).symm.trans (congrArg _ (uncurry_injective (uncurry_injective ?_)))
  rw [exchangeVariables, uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
    uncurry_curry, uncurry_natural_left, swapFamily, uncurry_curry]
  have h : A ◁ curry (fst A (Δ[0] : SSet.{u}) ≫ F) ≫ (ihom.ev A).app _ =
      fst A (Δ[0] : SSet.{u}) ≫ F := by
    rw [← uncurry_eq, uncurry_curry]
  change (α_ _ _ _).inv ≫ (β_ A B).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    B ◁ (A ◁ curry (fst A (Δ[0] : SSet.{u}) ≫ F) ≫ (ihom.ev A).app _) ≫ (ihom.ev B).app D = _
  rw [h, uncurry_eq]
  rfl

end HigherAlgebra.Quasicategories
