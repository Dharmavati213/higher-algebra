module

public import HASpec.Ch01.S04.S02.I025
import HigherAlgebra.Pointed.LoopFunctor
import HigherAlgebra.Spectra.LoopTower
import HigherToposTheory.Chapter6.LeftExactInfinityCategories

open HigherAlgebra.Pointed HigherAlgebra.Spectra
open HigherToposTheory.LeftExactInfinityCategories (admitsFiniteLimits_iff_exists_isLimitDiagram)

universe u

/-- Higher Algebra, Remark 1.4.2.25 (p. 147). If `C` admits finite limits,
`Sp(C)` is equivalent to the homotopy limit of the loop tower on `C∗`.
A functorial choice of loop squares exists in `C∗`, and any such choice
gives the comparison. -/
public theorem HABook.spectrumObjectsPointedLoopTower : HASpec.spectrumObjectsPointedLoopTower.{u} := by
  intro C _ hlim
  have hfin := (admitsFiniteLimits_iff_exists_isLimitDiagram C).mpr hlim
  obtain ⟨⟨t₀, ht₀⟩, hcomp⟩ := spectrumObjects_pointedLoopTower hfin
  exact ⟨⟨t₀, isLoopSection_iff.mp ht₀⟩, fun t ht => hcomp t (isLoopSection_iff.mpr ht)⟩
