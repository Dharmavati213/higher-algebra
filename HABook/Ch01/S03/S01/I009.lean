module

public import HASpec.Ch01.S03.S01.I009
import HigherAlgebra.DGCategory.Nerve.OrdinaryNerve

public section

open HigherAlgebra

universe w v u

namespace HABook

/-- Higher Algebra, Remark 1.3.1.9. The nerve of the underlying category. -/
theorem dgNerveOrdinary : HASpec.dgNerveOrdinary.{w, v, u} := by
  intro k _ C Map comp one h1 h2 h3 _ _ _ _ N e nat _ u hone hcomp
  let D : DGCategory.{w, v} k C :=
    ⟨Map, comp, one, h1 _ _ _ _ _ _, (h2 _ _ _).1, (h2 _ _ _).2, h3 _ _ _ _ _ _ _ _ _ _⟩
  let M : D.NerveModel := ⟨N, e, nat⟩
  have h := M.exists_nerve_iso_strictSubcomplex (u := u) hone hcomp
  exact ⟨M.strictSubcomplex, fun _ => M.mem_strictSubcomplex_iff, h⟩

end HABook
