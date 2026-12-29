module

public import HASpec.Ch01.S03.S01.I010
import HigherAlgebra.DGCategory.Nerve.Quasicategory

public section

open HigherAlgebra

universe w v u

namespace HABook

/-- Higher Algebra, Proposition 1.3.1.10. The differential graded nerve is an ∞-category. -/
theorem dgNerveQuasicategory : HASpec.dgNerveQuasicategory.{w, v, u} := by
  intro k _ C Map comp one h1 h2 h3 _ _ _ _ N e nat
  let D : DGCategory.{w, v} k C :=
    ⟨Map, comp, one, h1 _ _ _ _ _ _, (h2 _ _ _).1, (h2 _ _ _).2, h3 _ _ _ _ _ _ _ _ _ _⟩
  exact DGCategory.NerveModel.quasicategory (D := D) ⟨N, e, nat⟩

end HABook
