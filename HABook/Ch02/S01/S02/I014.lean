module

public import HASpec.Ch02.S01.S02.I014
import HigherAlgebra.Operads.InertImage
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

public section

open CategoryTheory HigherAlgebra HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.2.14. A coCartesian fibration of ∞-operads
preserves inert edges and is a categorical fibration. -/
theorem operadCocartesianIsFibration : HASpec.operadCocartesianIsFibration.{u} := by
  intro O _ r hr X _ p hp
  refine ⟨⟨rfl, ?_⟩, hp.1.isCategoricalFibration⟩
  rintro e ⟨⟨M, N, f, hf, hi⟩, he⟩
  refine ⟨⟨M, N, f, (Category.assoc e p r).trans hf, hi⟩, ?_⟩
  have : InnerFibration r := (innerFibration_nerve_iff_quasicategory _).mpr inferInstance
  -- Use the first operad axiom only over the given inert map.
  have hbase : nerveEdge f = (SSet.yonedaEquiv
      (X := FinitePointed.nerve.{u}) (n := ⦋1⦌)).symm (ComposableArrows.mk₁ f) := rfl
  let x := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e ≫ p)
  have hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ M := by
    unfold x
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hf, hbase]
    erw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨y, g, hg, hc⟩ := hr.1 M N f hi x hx
  refine Operads.isCocartesianEdge_map_of_exists_lift p r hp.1 e he
    (SSet.yonedaEquiv.symm g.edge) ?_ ?_ hc
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, g.src_eq]
    exact Equiv.symm_apply_apply _ _
  · rw [hf]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hbase]
    erw [Equiv.apply_symm_apply]
    exact hg

end HABook
