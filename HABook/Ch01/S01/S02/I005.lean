module

public import HASpec.Ch01.S01.S02.I005
import HigherAlgebra.Triangulated.Axioms

public section

open HigherAlgebra.Triangulated

universe v u

namespace HABook

/-- Higher Algebra, Definition 1.1.2.5, compared with Mathlib's `IsTriangulated`. The printed
axioms are the fields of `TriangulationAxioms`. -/
theorem triangulatedCategory : HASpec.triangulatedCategory.{v, u} := by
  intro D _ _ _ _ T _ S
  rw [← triangulationAxioms_iff T S]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

end HABook
