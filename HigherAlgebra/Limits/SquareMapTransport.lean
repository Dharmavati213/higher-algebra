module

public import HigherAlgebra.Limits.SquareMaps
public import HigherAlgebra.Quasicategories.TransformationComponents
import HigherToposTheory.Chapter6.PresheafToposCotensors

/-!
# Construction and transport of maps of squares

A homotopy between two squares gives a map of squares. Its values at 00 and 11 are the components
of the homotopy. We also change the ends of the two values of a map of squares along equalities of
objects, and do the same for the image of a map of squares under a functor.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Quasicategories
open HigherToposTheory.SliceClassification (homEdge)
open SSet
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

/-- A homotopy between two squares gives a map between them. Its values at 00 and 11 are the
components of the homotopy. -/
theorem hasSquareMap_of_homotopy {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (H : SSet.Homotopy s₁ s₂) :
    HasSquareMap (functionSpaceVertexEquiv _ C s₁) (functionSpaceVertexEquiv _ C s₂)
      (natTransComponent (natTransHom H) (squareShapeVertex 0 0))
      (natTransComponent (natTransHom H) (squareShapeVertex 1 1)) := by
  let e : Edge (functionSpaceVertexEquiv _ C s₁) (functionSpaceVertexEquiv _ C s₂) :=
    Edge.mk (SSet.yonedaEquiv (curry H.h))
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const,
          HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
        exact congrArg (functionSpaceVertexEquiv _ C) H.h₀)
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const,
          HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
        exact congrArg (functionSpaceVertexEquiv _ C) H.h₁)
  have hmap (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
      (e.map (evalAtVertex v C)).edge = (homEdge H v).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h)) ≫ evalAtVertex v C = _
    rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]
    exact (SliceClassification.homEdge_yoneda H v).symm
  exact ⟨e, homEdge H (squareShapeVertex 0 0), homEdge H (squareShapeVertex 1 1),
    hmap _, hmap _, (natTransComponent_natTransHom H _).symm,
    (natTransComponent_natTransHom H _).symm⟩

/-- Change the ends of the values at 00 and 11 of a map of squares along equalities. -/
theorem HasSquareMap.comp_eqToHom {C : SSet.{u}}
    {q q' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    {X₁ X₂ X₁' X₂' Y₁ Y₂ Y₁' Y₂' : C _⦋0⦌}
    {φ : mk X₁ ⟶ mk X₁'} {ψ : mk Y₁ ⟶ mk Y₁'}
    (h : HasSquareMap q q' φ ψ)
    (hX : mk X₂ = mk X₁) (hX' : mk X₁' = mk X₂')
    (hY : mk Y₂ = mk Y₁) (hY' : mk Y₁' = mk Y₂') :
    HasSquareMap q q' (eqToHom hX ≫ φ ≫ eqToHom hX') (eqToHom hY ≫ ψ ≫ eqToHom hY') := by
  obtain rfl : X₂ = X₁ := HomotopyCategory.objEquiv.symm.injective hX
  obtain rfl : X₁' = X₂' := HomotopyCategory.objEquiv.symm.injective hX'
  obtain rfl : Y₂ = Y₁ := HomotopyCategory.objEquiv.symm.injective hY
  obtain rfl : Y₁' = Y₂' := HomotopyCategory.objEquiv.symm.injective hY'
  simpa using h

/-- The image of a map of squares under a functor, with the ends of its values at 00 and 11
changed along equalities. -/
theorem HasSquareMap.map_comp_eqToHom {C C' : SSet.{u}}
    (F : C ⟶ C') {q₁ q₂ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    {r₁ r₂ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C') _⦋0⦌}
    {X₁ X₂ Y₁ Y₂ : C _⦋0⦌} {X₁' X₂' Y₁' Y₂' : C' _⦋0⦌}
    {φ : mk X₁ ⟶ mk X₂} {ψ : mk Y₁ ⟶ mk Y₂}
    (h : HasSquareMap q₁ q₂ φ ψ)
    (hr₁ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F).app (op ⦋0⦌) q₁ = r₁)
    (hr₂ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F).app (op ⦋0⦌) q₂ = r₂)
    (hX₁ : mk X₁' = (mapHomotopyCategory F).obj (mk X₁))
    (hX₂ : (mapHomotopyCategory F).obj (mk X₂) = mk X₂')
    (hY₁ : mk Y₁' = (mapHomotopyCategory F).obj (mk Y₁))
    (hY₂ : (mapHomotopyCategory F).obj (mk Y₂) = mk Y₂') :
    HasSquareMap r₁ r₂
      (eqToHom hX₁ ≫ (mapHomotopyCategory F).map φ ≫ eqToHom hX₂)
      (eqToHom hY₁ ≫ (mapHomotopyCategory F).map ψ ≫ eqToHom hY₂) := by
  subst hr₁ hr₂
  exact (h.map F).comp_eqToHom hX₁ hX₂ hY₁ hY₂

end HigherAlgebra.Limits
