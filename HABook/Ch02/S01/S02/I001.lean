module

public import HASpec.Ch02.S01.S02.I001
import HigherAlgebra.FinitePointed.Active

public section

open HigherAlgebra.FinitePointed

universe u

namespace HABook

/-- Higher Algebra, Definition 2.1.2.1, with the comparison to ordinary functions
and the checks for isomorphisms and composition. -/
theorem activeMorphism : HASpec.activeMorphism.{u} :=
  ⟨active_iff_exists, existsUnique_of_function, active_iso, active_comp⟩

end HABook
