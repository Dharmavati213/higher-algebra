module

public import HASpec.Ch01.S03.S05.I005
import HigherAlgebra.GrothendieckAbelian.FilteredColimitQuasiIso

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.GrothendieckAbelian

universe w v u

namespace HABook

/-- Higher Algebra, Remark 1.3.5.5: quasi-isomorphisms are closed under filtered colimits. -/
theorem filteredColimitQuasiIso : HASpec.filteredColimitQuasiIso.{w, v, u} := by
  intro A _ _ _ J _ _
  refine ⟨fun F G α c d hc hd h => ?_, preservesColimitsOfShape_homologyFunctor A _ J⟩
  exact (isStableUnderColimitsOfShape_quasiIso A (ComplexShape.down ℤ) J).condition
    F G c d hc hd α h (hc.map d α) (fun j => hc.ι_map _ _ j)

end HABook
