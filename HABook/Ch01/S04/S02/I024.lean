module

public import HASpec.Ch01.S04.S02.I024
import HigherAlgebra.Pointed.LoopFunctor
import HigherAlgebra.Spectra.Evaluation.ZeroSpherePushout
import HigherAlgebra.Spectra.LoopTower
import HigherToposTheory.Chapter6.LeftExactInfinityCategories

open HigherAlgebra.Pointed HigherAlgebra.Spectra
open HigherToposTheory.LeftExactInfinityCategories (admitsFiniteLimits_iff_exists_isLimitDiagram)

universe u

/-- Higher Algebra, Proposition 1.4.2.24 (p. 147). If `C` is pointed and admits finite limits,
then `Sp(C)` is equivalent to the homotopy limit of the loop tower on `C`, and the projection to
the last term of the tower corresponds to `Ω∞`. -/
public theorem HABook.spectrumObjectsLoopTower : HASpec.spectrumObjectsLoopTower.{u} := by
  intro C _ hC hlim _ _ _ s0 ⟨σ, hi, ha, hb, hσ, hs⟩ t ht
  obtain ⟨e, he, h⟩ := exists_categoricalEquivalence_spectrumObjects_loopTower hC
    ((admitsFiniteLimits_iff_exists_isLimitDiagram C).mpr hlim) (isLoopSection_iff.mpr ht)
    ⟨s0, isZeroSphere_of_isPushoutSquare σ hi ha hb hσ hs⟩ 0
  exact ⟨e, he, h ▸ .refl _⟩
