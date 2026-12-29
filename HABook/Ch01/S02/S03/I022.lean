module

public import HASpec.Ch01.S02.S03.I022
import HigherAlgebra.DoldKan.AlexanderWhitney.Normalized
import HigherAlgebra.DoldKan.QuasiInverse

public section

open CategoryTheory HigherAlgebra.DoldKan HigherAlgebra.MultiAdditive

universe v v' u u'

namespace HABook

/-- Higher Algebra, Construction 1.2.3.22. The Alexander–Whitney maps of a multi-additive functor
are chain maps, and the normalized map is determined by its square. -/
theorem alexanderWhitney : HASpec.alexanderWhitney.{v, v', u, u'} := by
  intro n A _ _ _ _ B _ _ _ _ F hF _ δ T ι h₁ h₂ h₃ N e NB eB
  have hF : IsMultiAdditive F := (isMultiAdditive_iff_preservesFiniteCoproducts F).2 hF
  let t : NatTotalComplexData F T := ⟨ι, fun K m => (h₁ K m).some, h₂, h₃⟩
  refine ⟨fun i => Normalization.projection (e i), Normalization.projection eB,
    fun i => Normalization.ofQuasiInverse_r_f (e i), Normalization.ofQuasiInverse_r_f eB,
    fun X => ?_⟩
  have ha (m : ℕ) := alexanderWhitney_f_eq_sum hF t X m (Finset.Nat.antidiagonalTuple n m)
    fun _ => Finset.Nat.mem_antidiagonalTuple
  refine ⟨⟨HigherAlgebra.DoldKan.alexanderWhitney hF t X, ha⟩, normalizedAlexanderWhitney hF t
    (fun i => Normalization.ofQuasiInverse (e i) (X i)) (Normalization.ofQuasiInverse eB _),
    fun m c => ?_⟩
  exact Iff.trans (Eq.congr_right (congrArg (· ≫ _) (ha m).symm))
    (r_f_comp_eq_iff_eq_normalizedAlexanderWhitney_f hF t _ _ m c)

end HABook
