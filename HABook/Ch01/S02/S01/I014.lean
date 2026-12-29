module

public import HASpec.Ch01.S02.S01.I014
import HigherAlgebra.Localization.Quasisaturated

public section

open CategoryTheory SSet HigherToposTheory HigherAlgebra.Localization
open scoped Simplicial

universe w u

namespace HABook

/-- Higher Algebra, Definition 1.2.1.14. The printed conditions are the fields of
`IsQuasisaturated`. The generated collection is the intersection of all quasisaturated collections
that contain the given one. -/
theorem quasisaturated : HASpec.quasisaturated.{w, u} := by
  intro C _ _ Q
  have hQ (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Q S ↔ IsQuasisaturated S :=
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩
  simp only [hQ]
  exact ⟨fun _ hF => .sInter hF,
    fun S => ⟨_, isLeast_quasisaturation S, fun _ hT => hT.unique (isLeast_quasisaturation S)⟩,
    fun hC S => isStronglySaturatedClass_iff_isQuasisaturated hC S⟩

end HABook
