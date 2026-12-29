module

public import HASpec.Ch01.S03.S01.I011
import HigherAlgebra.DGCategory.Nerve.HomotopyCategory

public section

open HigherAlgebra

universe w v u

namespace HABook

/-- Higher Algebra, Remark 1.3.1.11. The homotopy category of the differential graded nerve. -/
theorem dgNerveHomotopyCategory : HASpec.dgNerveHomotopyCategory.{w, v, u} := by
  intro k _ C Map comp one h1 h2 h3 _ _ _ _ N e nat _ _ _ _ _ ε hone hcomp
  let D : DGCategory.{w, v} k C :=
    ⟨Map, comp, one, h1 _ _ _ _ _ _, (h2 _ _ _).1, (h2 _ _ _).2, h3 _ _ _ _ _ _ _ _ _ _⟩
  let M : D.NerveModel := ⟨N, e, nat⟩
  exact M.existsUnique_functor_homotopyCategory ε (fun X => hone X (D.oneCycle X) rfl)
    fun _ _ _ f g => hcomp _ _ _ f g (DGCategory.compCycles g f) rfl

end HABook
