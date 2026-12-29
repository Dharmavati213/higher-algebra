module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible

/-!
# Exact colimits and quasi-isomorphisms

If the colimits of shape `J` in an abelian category are exact, then homology of complexes commutes
with them. Consequently the quasi-isomorphisms are closed under colimits of shape `J`. This
applies to filtered colimits in a Grothendieck abelian category. The complexes may have any shape.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HigherAlgebra.GrothendieckAbelian

variable (A : Type*) [Category* A] [Abelian A] {ι : Type*} (c : ComplexShape ι)
  (J : Type*) [Category* J] [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]

/-- Homology of complexes commutes with colimits of shape `J` if these colimits are exact. -/
theorem preservesColimitsOfShape_homologyFunctor (n : ι) :
    PreservesColimitsOfShape J (HomologicalComplex.homologyFunctor A c n) :=
  inferInstanceAs (PreservesColimitsOfShape J
    (HomologicalComplex.shortComplexFunctor A c n ⋙ ShortComplex.homologyFunctor A))

/-- Quasi-isomorphisms are closed under colimits of shape `J` if these colimits are exact. -/
theorem isStableUnderColimitsOfShape_quasiIso :
    (HomologicalComplex.quasiIso A c).IsStableUnderColimitsOfShape J where
  condition X₁ X₂ c₁ c₂ hc₁ hc₂ f hf α hα := by
    rw [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have := preservesColimitsOfShape_homologyFunctor A c J n
    let H := HomologicalComplex.homologyFunctor A c n
    refine MorphismProperty.IsStableUnderColimitsOfShape.condition
      (W := MorphismProperty.isomorphisms A) (J := J) _ _ _ _
      (isColimitOfPreserves H hc₁) (isColimitOfPreserves H hc₂) (Functor.whiskerRight f H)
      (fun j => ?_) (H.map α) (fun j => ?_)
    · have : QuasiIso (f.app j) := hf j
      exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap (f.app j) n))
    · change H.map (c₁.ι.app j) ≫ H.map α = H.map (f.app j) ≫ H.map (c₂.ι.app j)
      rw [← H.map_comp, ← H.map_comp, hα]

end HigherAlgebra.GrothendieckAbelian
