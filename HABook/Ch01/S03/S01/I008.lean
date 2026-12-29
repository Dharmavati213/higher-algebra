module

public import HASpec.Ch01.S03.S01.I008
import HigherAlgebra.DGCategory.Nerve.LowSimplices

public section

open HigherAlgebra

universe w v u

namespace HABook

/-- Higher Algebra, Example 1.3.1.8. The simplices of dimension at most two. -/
theorem dgNerveLowSimplices : HASpec.dgNerveLowSimplices.{w, v, u} := by
  intro k _ C Map comp one h1 h2 h3 _ _ _ _ N e nat
  let D : DGCategory.{w, v} k C :=
    ⟨Map, comp, one, h1 _ _ _ _ _ _, (h2 _ _ _).1, (h2 _ _ _).2, h3 _ _ _ _ _ _ _ _ _ _⟩
  let M : D.NerveModel := ⟨N, e, nat⟩
  exact ⟨M.vertex_bijective, ⟨M.edge_injective, M.exists_edge_eq_iff⟩,
    ⟨M.triangle_injective, M.exists_triangle_eq_iff⟩, M.vertex_δ_of_edge_eq,
    M.edge_δ_of_triangle_eq⟩

end HABook
