module

public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Equivalences and factorization systems

An edge of a quasicategory with a factorization system is an equivalence if and only if it belongs
to both classes.
-/

public section

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.FactorizationSystems

/-- An edge is an equivalence if and only if it belongs to both classes of a factorization
system. -/
theorem isEquivalenceEdge_iff_mem_and_mem {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (F : IsFactorizationSystem SL SR)
    {e : (Δ[1] : SSet.{u}) ⟶ C} : IsEquivalenceEdge e ↔ e ∈ SL ∧ e ∈ SR := by
  refine ⟨fun h ↦ ⟨F.left_of_isEquivalenceEdge h, F.right_of_isEquivalenceEdge h⟩,
    fun ⟨hl, hr⟩ ↦ ?_⟩
  have he : SSet.yonedaEquiv.symm (Edge.mk' (SSet.yonedaEquiv e)).edge = e :=
    Equiv.symm_apply_apply _ _
  rw [← he] at hl hr ⊢
  exact (EdgeClass.isEquivalenceEdge_edge_iff _).2
    (EdgeClass.HomMem.isIso F (EdgeClass.homMem_homMk hl) (EdgeClass.homMem_homMk hr))

end HigherAlgebra.FactorizationSystems
