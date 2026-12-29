module

public import HASpec.Ch02.S01.S01.I003
import HigherAlgebra.ColoredOperad.Simplicial.CompositionMaps

public section

universe u v w

namespace HABook

open HigherAlgebra SimplicialColoredOperad

/-- Higher Algebra, Variant 2.1.1.3. A simplicial colored operad can be given by simplicial
composition maps or by a composition of `n`-simplices for each `n`. Both forms are the same data. -/
theorem simplicialColoredOperad : HASpec.simplicialColoredOperad.{u, v, w} := by
  intro O Mul one
  let Φ := compositionMapsEquiv (Mul := Mul) one
  refine ⟨(Equiv.subtypeEquivRight fun c ↦ ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩,
      fun h ↦ ⟨h.comp_one, h.one_comp, h.assoc⟩⟩).trans (Φ.trans
    { toFun S := ⟨S.1.comp, by
        obtain ⟨S, rfl⟩ := S
        exact ⟨S.map_comp, fun n ↦ ⟨S.comp_one n, S.one_comp n, S.assoc n⟩⟩⟩
      invFun d := ⟨⟨one, d.1, d.2.1, fun n ↦ (d.2.2 n).1, fun n ↦ (d.2.2 n).2.1,
        fun n ↦ (d.2.2 n).2.2⟩, rfl⟩
      left_inv S := Subtype.ext (SimplicialColoredOperad.ext S.2.symm rfl)
      right_inv _ := rfl }), ?_⟩
  intro c n I J _ _ F _ e X W Y Z h s
  exact (compositionMapsEquiv_comp one ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩ e h s).symm

end HABook
