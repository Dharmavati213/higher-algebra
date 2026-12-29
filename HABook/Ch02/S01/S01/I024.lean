module

public import HASpec.Ch02.S01.S01.I024
import HigherAlgebra.ColoredOperad.Simplicial.NerveMap

public section

universe u v t

namespace HABook

open HigherAlgebra SimplicialColoredOperad

/-- Higher Algebra, Remark 2.1.1.24. The operadic nerve has a unique projection to the nerve of
finite pointed sets with the given values on edges. It is functorial over this nerve. -/
theorem operadicNerveProjection : HASpec.operadicNerveProjection.{u, v, t} := by
  intro ι O Mul one comp H
  let S (a : ι) : SimplicialColoredOperad (O a) (Mul a) := ⟨one a, @comp a, (H a).1,
    fun n ↦ ((H a).2 n).1, fun n ↦ ((H a).2 n).2.1, fun n ↦ ((H a).2 n).2.2⟩
  let C (a : ι) := Operators.enrichedCategory (S := S a)
  refine ⟨fun a ↦ (C a).id_comp, fun a ↦ (C a).comp_id, fun a ↦ (C a).assoc,
    fun a ↦ (S a).eq_operadicNerveProjection_iff,
    fun {a b} F ↦ Hom.nerveMap (S := S a) (S' := S b) ⟨F.1.1, F.1.2, F.2.1, F.2.2⟩,
    fun {a b} F ↦ ?_, fun a ↦ ?_, fun {a b c} F G ↦ ?_⟩
  · let F' : Hom (S a) (S b) := ⟨F.1.1, F.1.2, F.2.1, F.2.2⟩
    exact ⟨F'.operatorsMap.map_id, F'.operatorsMap.map_comp, rfl⟩
  · let I := Hom.id (S a)
    exact ⟨⟨⟨I.color, I.map⟩, I.map_one, I.map_comp⟩, rfl, Hom.nerveMap_id (S a)⟩
  · let F' : Hom (S a) (S b) := ⟨F.1.1, F.1.2, F.2.1, F.2.2⟩
    let G' : Hom (S b) (S c) := ⟨G.1.1, G.1.2, G.2.1, G.2.2⟩
    let K := F'.comp G'
    exact ⟨⟨⟨K.color, K.map⟩, K.map_one, K.map_comp⟩, rfl, Hom.nerveMap_comp F' G'⟩

end HABook
