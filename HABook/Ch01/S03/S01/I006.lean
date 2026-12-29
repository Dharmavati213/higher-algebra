module

public import HASpec.Ch01.S03.S01.I006
import HigherAlgebra.DGCategory.Nerve.Basic

public section

open HigherAlgebra

universe w v u

namespace HABook

/-- Higher Algebra, Construction 1.3.1.6. The coherent families form a simplicial set. -/
theorem dgNerve : HASpec.dgNerve.{w, v, u} := by
  intro k _ C Map comp one h1 h2 h3
  let D : DGCategory.{w, v} k C :=
    ⟨Map, comp, one, h1 _ _ _ _ _ _, (h2 _ _ _).1, (h2 _ _ _).2, h3 _ _ _ _ _ _ _ _ _ _⟩
  exact ⟨fun _ _ α _ hx => DGCategory.IsCoherent.pullback (D := D) α hx,
    fun _ => DGCategory.pullback_id (D := D),
    fun _ _ _ β α x => DGCategory.pullback_comp (D := D) α x β,
    D.nerveModel.toSSet, D.nerveModel.equiv, D.nerveModel.equiv_map⟩

end HABook
