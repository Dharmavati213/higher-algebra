module

public import HigherAlgebra.Quasicategory.FiberwiseArrowDiagrams
public import HigherAlgebra.Spectra.Fiberwise
import HigherAlgebra.Excision.Reduction
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Quasicategory.ArrowTargetFiber
import HigherToposTheory.Chapter5.PresentableSectionLocalization

/-!
# Spectrum objects in the fibers of the target evaluation

Let `C` be an ∞-category with pullbacks. The fiber over `c` of the target evaluation
`Fun(Δ¹, C) ⟶ C` consists of the arrows with target `c`. A functor from the pointed finite spaces
to this fiber is a spectrum object if and only if the functor of its sources is excisive and its
value at a final object is an equivalence.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Quasicategory
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

variable {C : SSet.{u + 1}} [C.Quasicategory]

/-- A diagram of arrows with constant target is a spectrum object in a fiber of the target
evaluation if and only if the diagram of its sources is excisive and its value at the final object
`z` is an equivalence. -/
theorem isSourceProperty_isFiberSpectrum (hC : IsCartesianFibration (arrowEndpoint C 1))
    {z : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌} (hz : IsFinal _ z) :
    IsSourceProperty (C := C) z IsExcisive (IsFiberSpectrum (arrowEndpoint C 1)) := by
  have : (pointedFiniteSpaces.{u} : SSet.{u + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  intro Z c h
  let F : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ strictFiber (arrowEndpoint C 1) c :=
    pullback.lift Z (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by rw [h, SSet.const_comp]; simp)
  have hF : F ≫ pullback.fst _ _ = Z := pullback.lift_fst _ _ _
  clear_value F
  subst hF
  rw [fiberwiseSpectra.isFiberSpectrum_comp_fst_iff, IsSpectrumObject, and_comm]
  refine and_congr (forall₂_congr fun σ _ ↦ ?_) ?_
  · rw [isPullbackSquare_arrowTargetFiber_iff hC]
    rfl
  · have h := preservesFinal_iff F ((SimplicialMap.isHFinal_iff_isFinal z).2 hz)
    have : (strictFiber (arrowEndpoint C 1) c).Quasicategory :=
      PresentableSectionLocalization.quasicategory_strictFiber_of_isCartesianFibration hC c
    simp only [SimplicialMap.isHFinal_iff_isFinal (S := strictFiber (arrowEndpoint C 1) c),
      SimplicialMap.isHFinal_iff_isFinal (S := (pointedFiniteSpaces.{u} : SSet.{u + 1}))] at h
    exact h.trans (isFinal_arrowTargetFiber_iff c _)

end HigherAlgebra.Spectra
