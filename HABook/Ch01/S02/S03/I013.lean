module

public import HASpec.Ch01.S02.S03.I013
import HigherAlgebra.DoldKan.QuasiInverse
import Mathlib.CategoryTheory.Idempotents.Basic

public section


universe u

namespace HABook

/-- Higher Algebra, Lemma 1.2.3.13. The Dold–Kan construction is an equivalence for every idempotent
complete additive category, in particular for abelian groups. -/
theorem doldKanAbelianGroups : HASpec.doldKanAbelianGroups.{u} :=
  HigherAlgebra.DoldKan.isEquivalence_Γ₀

end HABook
