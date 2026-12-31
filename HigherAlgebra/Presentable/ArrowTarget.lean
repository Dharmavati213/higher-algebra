module

public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.SlicePresentability

/-!
# The target evaluation of a presentable ∞-category

Let `C` be a presentable ∞-category. The evaluation of arrows at their targets,
`Fun(Δ¹, C) ⟶ C`, is a presentable fibration. It is a Cartesian fibration because `C` has pullbacks.
It is a coCartesian fibration for every ∞-category `C`. The fiber over an object `c` is equivalent
to the ∞-category of objects over `c`, which is presentable.
-/

public section

open HigherToposTheory
open HigherToposTheory.PresentableFibrations (IsPresentableFibration)
open LeanFormalizations.Quasicategories (arrowEndpoint)

universe u

namespace HigherAlgebra.Presentable

/-- The target evaluation `Fun(Δ¹, C) ⟶ C` of a presentable ∞-category `C` is a presentable
fibration. -/
theorem isPresentableFibration_arrowEndpoint_one {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsPresentableFibration.{u, u + 1} (arrowEndpoint C 1) where
  isCartesian := ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_of_isPresentable hC
  isCocartesian := isCocartesianFibration_arrowEndpoint_one C
  fiberPresentable s := hC.fixedTargetArrowFiber (SSet.const s)

end HigherAlgebra.Presentable
