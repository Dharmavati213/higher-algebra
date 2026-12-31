module

public import HASpec.Ch01.S04.S02.I025
import HigherAlgebra.Pointed.LoopFunctor
import HigherAlgebra.Spectra.LoopTower
import HigherAlgebra.Spectra.ShiftedEvaluation
import HigherToposTheory.Chapter6.LeftExactInfinityCategories

open HigherAlgebra.Pointed HigherAlgebra.Spectra
open HigherToposTheory.LeftExactInfinityCategories (admitsFiniteLimits_iff_exists_isLimitDiagram)

universe u

/-- Higher Algebra, Remark 1.4.2.25 (p. 147). If `C` admits finite limits,
`Sp(C)` is equivalent to the homotopy limit of the loop tower on `C∗`.
A functorial choice of loop squares exists in `C∗`, and any such choice
gives the comparison. -/
public theorem HABook.spectrumObjectsPointedLoopTower :
    HASpec.spectrumObjectsPointedLoopTower.{u} := by
  intro C _ hlim
  obtain ⟨z⟩ := nonempty_zeroSphere.{u}
  obtain ⟨⟨t, ht⟩, h⟩ := spectrumObjects_pointedLoopTower
    ((admitsFiniteLimits_iff_exists_isLimitDiagram C).mpr hlim) z
  refine ⟨⟨t, isLoopSection_iff.mp ht⟩, fun t ht => ?_⟩
  obtain ⟨e, he, -⟩ := h t (isLoopSection_iff.mpr ht)
  exact ⟨e, he⟩
