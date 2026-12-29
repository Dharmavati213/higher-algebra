module

public import HASpec.Ch01.S02.S03.I024
import HigherAlgebra.DoldKan.AlexanderWhitney.Normalized
import HigherAlgebra.DoldKan.QuasiInverse

public section

open CategoryTheory HigherAlgebra.DoldKan HigherAlgebra.MultiAdditive

universe v v' u u'

namespace HABook

/-- Higher Algebra, Remark 1.2.3.24. The Alexander–Whitney maps and the normalized maps are natural
in the family of simplicial objects. -/
theorem alexanderWhitneyNatural : HASpec.alexanderWhitneyNatural.{v, v', u, u'} := by
  intro n A _ _ _ B _ _ _ F hF _ δ T ι h₁ h₂ h₃ S C
  have hF : IsMultiAdditive F := (isMultiAdditive_iff_preservesFiniteCoproducts F).2 hF
  let t : NatTotalComplexData F T := ⟨ι, fun K m => (h₁ K m).some, h₂, h₃⟩
  refine ⟨
    { app := alexanderWhitney hF t
      naturality := fun _ _ => alexanderWhitney_naturality hF t },
    fun X m => alexanderWhitney_f_eq_sum hF t X m (Finset.Nat.antidiagonalTuple n m)
      fun _ => Finset.Nat.mem_antidiagonalTuple, fun N e NB eB => ?_⟩
  refine ⟨fun i => Normalization.projection (e i), Normalization.projection eB,
    fun i => Normalization.ofQuasiInverse_r_f (e i), Normalization.ofQuasiInverse_r_f eB,
    { app := fun X => normalizedAlexanderWhitney hF t
        (fun i => Normalization.ofQuasiInverse (e i) (X i)) (Normalization.ofQuasiInverse eB _)
      naturality := fun X Y f => ?_ },
    fun X => r_comp_normalizedAlexanderWhitney hF t _ _⟩
  exact normalizedAlexanderWhitney_naturality hF t _ _ _ _ f (fun i => (N i).map (f i))
    (NB.map (S.map f)) (fun i => Normalization.ofQuasiInverse_naturality (e i) (f i))
    (Normalization.ofQuasiInverse_naturality eB (S.map f))

end HABook
