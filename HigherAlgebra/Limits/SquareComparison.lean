module

public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CoherentSquareLimits
import HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter2.OppositeColimitDiagrams
import all HigherToposTheory.Chapter4.PushoutPasting

/-!
# Coherent squares in Higher Algebra

For HA Definitions 1.1.1.4 and 1.1.1.6 (September 2017, pp. 18–19), read the
same product diagram as a cone and a cocone. The two slice computations from
HTT's OppositeColimitDiagrams identify the entire joined maps, including both
triangles. No choice of zero object is involved.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
  (CoherentSquare squareConeEquiv squareCoconeEquiv fiberCofiberSquareShapeIso
   leftJoinExtensionsSimplexEquiv joinExtensionsSimplexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)

private theorem coconeChart :
    fiberCofiberSquareShapeIso.inv ≫ horn22LeftConeIsoSquare.hom ≫ σ =
      horn20RightConeIsoSquare.hom ≫ σ := by
  have h := StronglySaturatedClasses.arrowCoherentPushoutSquare_eq_horn20RightConeIsoSquare
    (curry σ)
  rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq_horn22LeftConeIsoSquare,
    uncurry_curry] at h
  exact h

private theorem coneComparison (s : CoherentSquare C) :
    IsLimitDiagram s ↔ LeanFormalizations.Quasicategories.IsPullbackSquare s := by
  unfold IsLimitDiagram
  rw [isInfinityLimit_iff_isLimitCone]
  refine Iff.of_eq (congrArg (LeanFormalizations.Quasicategories.IsLimitCone
    (squareConeEquiv C s).1) ?_)
  apply (leftJoinExtensionsSimplexEquiv _ ⦋0⦌).injective
  apply Subtype.ext
  exact (sharedOvercategoryVertex_right (squareConeEquiv C s).1 _).trans
    (congrArg Subtype.val ((simplicialOvercategoryVertexEquiv (squareConeEquiv C s).1).apply_symm_apply ⟨s, rfl⟩))

private theorem coconeComparison (s : CoherentSquare C) :
    IsColimitDiagram (fiberCofiberSquareShapeIso.inv ≫ s) ↔
      LeanFormalizations.Quasicategories.IsPushoutSquare s := by
  rw [IsColimitDiagram, isInfinityColimit_iff_isColimitCocone]
  refine Iff.of_eq (congrArg (LeanFormalizations.Quasicategories.IsColimitCocone
    (squareCoconeEquiv C s).1) ?_)
  apply (joinExtensionsSimplexEquiv _ ⦋0⦌).injective
  apply Subtype.ext
  exact (sharedUndercategoryVertex_right (squareCoconeEquiv C s).1 _).trans
    (congrArg Subtype.val ((simplicialUndercategoryVertexEquiv (squareCoconeEquiv C s).1).apply_symm_apply
      ⟨fiberCofiberSquareShapeIso.inv ≫ s, rfl⟩))

private theorem spanChart :
    (squareCoconeEquiv C (horn22LeftConeIsoSquare.hom ≫ σ)).1 =
      simplicialJoinInl Λ[2, 0] Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ σ :=
  congrArg (simplicialJoinInl Λ[2, 0] Δ[0] ≫ ·) (coconeChart σ)

private theorem cospanChart :
    (squareConeEquiv C (horn22LeftConeIsoSquare.hom ≫ σ)).1 =
      productSquareCospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ := by
  change LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ≫
    horn22LeftConeIsoSquare.hom ≫ σ = _
  rw [horn22LeftConeIsoSquare_hom_eq, Category.assoc, productSquareCospan_eq_assoc]

/-- The two universal properties on one coherent square. The lower-left
vertex is the source of cospan leg 12 and the target of span leg 02. -/
theorem squareComparison :
    let s := horn22LeftConeIsoSquare.hom ≫ σ
    (IsPullbackSquare σ ↔ LeanFormalizations.Quasicategories.IsPullbackSquare s) ∧
    (IsPushoutSquare σ ↔ LeanFormalizations.Quasicategories.IsPushoutSquare s) ∧
    (squareConeEquiv C s).1.app (op ⦋0⦌)
      (horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        σ.app (op ⦋0⦌) (squareShapeVertex 0 1) ∧
    (squareCoconeEquiv C s).1.app (op ⦋0⦌)
      (horn₂₀.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
        σ.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
  refine ⟨coneComparison _, ?_, ?_, ?_⟩
  · rw [IsPushoutSquare, ← coconeChart σ]
    exact coconeComparison _
  · change (horn₂₂.ι₁₂ ≫ (squareConeEquiv C (horn22LeftConeIsoSquare.hom ≫ σ)).1).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [cospanChart, ← Category.assoc, productSquareCospan_second]
    rfl
  · have h : horn₂₀.ι₀₂ ≫ simplicialJoinInl Λ[2, 0] Δ[0] ≫
        horn20RightConeIsoSquare.{u}.hom =
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) := by
      apply (cancel_mono squareIsoNerve.hom).1
      rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
      apply SSet.yonedaEquiv.injective
      apply ComposableArrows.ext₁ <;> rfl
    change (horn₂₀.ι₀₂ ≫ (squareCoconeEquiv C (horn22LeftConeIsoSquare.hom ≫ σ)).1).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = _
    rw [spanChart, ← Category.assoc (simplicialJoinInl _ _), ← Category.assoc, h]
    rfl

/-- The specified top edge for a cofiber is the first leg of the span. -/
theorem squareTopEdge :
    horn₂₀.ι₀₁ ≫ (squareCoconeEquiv C (horn22LeftConeIsoSquare.hom ≫ σ)).1 =
      StronglySaturatedClasses.squareTopEdge σ := by
  rw [spanChart, StronglySaturatedClasses.squareTopEdge,
    ← Category.assoc (simplicialJoinInl _ _), ← Category.assoc]
  congr 1
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₁ <;> rfl

/-- The specified right edge for a fiber is the first leg of the cospan. -/
theorem squareRightEdge :
    horn₂₂.ι₀₂ ≫ (squareConeEquiv C (horn22LeftConeIsoSquare.hom ≫ σ)).1 =
      StronglySaturatedClasses.squareRightEdge σ := by
  rw [cospanChart, ← Category.assoc, productSquareCospan_first, ← Category.assoc,
    StronglySaturatedClasses.squareRightEdge]
  congr 1

end HigherAlgebra.Limits
