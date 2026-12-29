module

public import HASpec.Ch02.S01.S02.I013
import HigherAlgebra.Operads.CocartesianLifts
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.CocartesianComposition

public section

open CategoryTheory HigherAlgebra HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Definition 2.1.2.13. The inert edge comparisons, identity and
composition checks use the reading by condition (a) of Proposition 2.1.2.12. -/
theorem operadCocartesianFibration : HASpec.operadCocartesianFibration.{u} := by
  intro O _ r hr
  refine ⟨?_, ?_, ?_⟩
  · intro X _ p hp e
    constructor
    · rintro ⟨⟨M, N, f, hf, hi⟩, he⟩
      have : InnerFibration (p ≫ r) :=
        (innerFibration_nerve_iff_quasicategory _).mpr inferInstance
      apply Operads.isCocartesianEdge_of_comp_of_exists_lift p r hp.1 e he
      -- Lift the inert map f in the base operad starting at the image of the source.
      have hbase : nerveEdge f = (SSet.yonedaEquiv
          (X := FinitePointed.nerve.{u}) (n := ⦋1⦌)).symm (ComposableArrows.mk₁ f) := rfl
      let x := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e ≫ p)
      have hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ M := by
        unfold x
        rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hf, hbase]
        erw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl
      obtain ⟨y, g, hg, hc⟩ := hr.1 M N f hi x hx
      refine ⟨SSet.yonedaEquiv.symm g.edge, ?_, ?_, hc⟩
      · rw [stdSimplex.δ_comp_yonedaEquiv_symm, g.src_eq]
        exact Equiv.symm_apply_apply _ _
      · rw [hf]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hbase]
        erw [Equiv.apply_symm_apply]
        exact hg
    · rintro he ⟨⟨M, N, f, hf, hi⟩, hg⟩
      exact ⟨⟨M, N, f, (Category.assoc e p r).symm.trans hf, hi⟩,
        Operads.isCocartesianEdge_comp p r e he hg⟩
  · refine ⟨(isCocartesianFibration_iff_shared _).mpr
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso (𝟙 O)), ?_⟩
    rw [Category.id_comp]
    exact hr
  · intro X Y _ _ p q hp hq
    refine ⟨(isCocartesianFibration_iff_shared _).mpr
      (LeanFormalizations.Quasicategories.cocartesianFibrations_comp q p
        ((isCocartesianFibration_iff_shared q).mp hq.1)
        ((isCocartesianFibration_iff_shared p).mp hp.1)), ?_⟩
    rw [Category.assoc]
    exact hq.2

end HABook
