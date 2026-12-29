module

public import HASpec.Ch02.S01.S03.I004
import HigherAlgebra.Operad.DiagramOperad

public section

open HigherAlgebra.Operad HigherAlgebra.Quasicategory

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.3.4. -/
theorem diagramOperad : HASpec.diagramOperad.{u} := by
  intro O X _ _ r p hr hp K
  refine ⟨?_, ?_, exists_iso_relativeAlgebraSubcomplex_fiberwiseDiagrams hr.1 hp.1 (.id _) K⟩
  · obtain ⟨hD, h⟩ := IsInfinityOperad.fiberwiseDiagrams hr hp.1 hp.2 K
    exact ⟨hD, fiberwiseDiagrams.isCocartesianFibration_proj hp.1, h⟩
  · choose e he using fiberwiseDiagrams.exists_strictFiber_iso K p
    refine ⟨e, he, fun T U g F ⟨H, h₀, h₁, h, hc⟩ ↦ ?_⟩
    obtain ⟨L, hL⟩ := fiberwiseDiagrams.exists_isEdgeTransport_proj hp.1
      (IsEdgeTransport.mk (g := g) h₀ h₁ h hc) (he T) (he U)
    exact ⟨L, hL.ι₀_comp, hL.ι₁_comp, hL.comp_eq, hL.isCocartesianEdge⟩

end HABook
