module

public import HASpec.Ch02.S01.S02.I003
import HigherAlgebra.FactorizationSystems.Basic
import HigherAlgebra.Operad.InertActiveFactorization
import HigherToposTheory.Chapter2.NerveSimplices

public section

open CategoryTheory
open HigherToposTheory.NerveSimplices (edgeEquiv)

universe u

namespace HABook

/-- Higher Algebra, Definition 2.1.2.3. Each edge of an ∞-operad lies over exactly one map of finite
pointed sets. The other claims hold because the inert edges and the active edges are the two classes
of a factorization system: the equivalences are the edges in both classes, and each class is closed
under composition. -/
theorem activeInertMorphisms : HASpec.activeInertMorphisms.{u} := by
  intro X _ p h
  have F := HigherAlgebra.Operad.HasInertLifts.isFactorizationSystem (p := p) h.1
  exact ⟨fun e ↦ ⟨edgeEquiv.symm (e ≫ p), (edgeEquiv.apply_symm_apply _).symm,
      fun _ hf ↦ (edgeEquiv.symm_apply_eq.2 hf).symm⟩,
    fun _ ↦ HigherAlgebra.FactorizationSystems.isEquivalenceEdge_iff_mem_and_mem F,
    F.left_comp, F.right_comp⟩

end HABook
