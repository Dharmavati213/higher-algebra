module

public import HigherAlgebra.Limits.SquareMaps
public import HigherAlgebra.Quasicategories.RepresentedMorphisms
public import HigherAlgebra.Quasicategories.TransformationComponents
import HigherAlgebra.Limits.Rectangles
-- `natTransHom` and `natTransWhiskerLeft` are not exposed, and no public lemma describes them by
-- an edge and by the functor on homotopy categories.
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison

/-!
# Construction and transport of maps of squares

A homotopy between two squares gives a map of squares. Its values at 00 and 11 are the components
of the homotopy. We also change the ends of the two values of a map of squares along equalities of
objects, and do the same for the image of a map of squares under a functor.

For squares of functors we need the same operations on natural transformations. A homotopy between
two functors, as an arrow of the functor quasicategory, represents its class. The restriction of a
class along a functor is its image in the homotopy category, with the ends changed along
equalities. The ends of a homotopy are changed by `homotopyCast`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Quasicategories
open HigherToposTheory.SliceClassification (homEdge)
open SSet
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {K L C : SSet.{u}}

/-- A homotopy, as an arrow of the functor quasicategory, represents its class. -/
theorem represents_natTransHom {f g : K ⟶ C} (H : SSet.Homotopy f g) :
    Represents (curry H.h) (natTransHom H) :=
  ⟨natTransEdge H, Equiv.symm_apply_apply _ _, rfl⟩

/-- Restriction of a natural transformation along a functor is the image under the restriction
functor, with the ends changed along equalities. -/
theorem exists_natTransWhiskerLeft_eq (k : L ⟶ K) {f g : K ⟶ C}
    {f' g' : L ⟶ C} (hf : k ≫ f = f') (hg : k ≫ g = g') :
    ∃ p q, natTransWhiskerLeft k hf hg =
      fun φ ↦ eqToHom p ≫ (mapHomotopyCategory ((pre k).app C)).map φ ≫ eqToHom q :=
  ⟨_, _, rfl⟩

/-- A homotopy with its ends replaced by equal functors. -/
@[expose] def homotopyCast {f f' g g' : K ⟶ C} (hf : f = f') (hg : g = g') (H : SSet.Homotopy f g) :
    SSet.Homotopy f' g' :=
  hf ▸ hg ▸ H

/-- The change of the ends does not change the cylinder. -/
theorem homotopyCast_h {f g f' g' : K ⟶ C} (hf : f = f') (hg : g = g')
    (H : SSet.Homotopy f g) : (homotopyCast hf hg H).h = H.h := by
  subst hf hg; rfl

end HigherAlgebra.Quasicategories

namespace HigherAlgebra.Limits

/-- A homotopy between two squares gives a map between them. Its values at 00 and 11 are the
components of the homotopy. -/
theorem hasSquareMap_of_homotopy {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (H : SSet.Homotopy s₁ s₂) :
    HasSquareMap (functionSpaceVertexEquiv _ C s₁) (functionSpaceVertexEquiv _ C s₂)
      (natTransComponent (natTransHom H) (squareShapeVertex 0 0))
      (natTransComponent (natTransHom H) (squareShapeVertex 1 1)) :=
  have h (v) : Represents (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H.h)
      (natTransComponent (natTransHom H) v) :=
    ⟨homEdge H v, SliceClassification.homEdge_yoneda H v, (natTransComponent_natTransHom H v).symm⟩
  hasSquareMap_iff_exists_represents.2 ⟨H.h, H.h₀, H.h₁, h _, h _⟩

/-- Change the ends of the values at 00 and 11 of a map of squares along equalities. -/
theorem HasSquareMap.comp_eqToHom {C : SSet.{u}}
    {q q' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    {X₁ X₂ X₁' X₂' Y₁ Y₂ Y₁' Y₂' : C _⦋0⦌}
    {φ : mk X₁ ⟶ mk X₁'} {ψ : mk Y₁ ⟶ mk Y₁'}
    (h : HasSquareMap q q' φ ψ)
    (hX : mk X₂ = mk X₁) (hX' : mk X₁' = mk X₂')
    (hY : mk Y₂ = mk Y₁) (hY' : mk Y₁' = mk Y₂') :
    HasSquareMap q q' (eqToHom hX ≫ φ ≫ eqToHom hX') (eqToHom hY ≫ ψ ≫ eqToHom hY') := by
  obtain rfl : X₂ = X₁ := HomotopyCategory.objEquiv.symm.injective hX
  obtain rfl : X₁' = X₂' := HomotopyCategory.objEquiv.symm.injective hX'
  obtain rfl : Y₂ = Y₁ := HomotopyCategory.objEquiv.symm.injective hY
  obtain rfl : Y₁' = Y₂' := HomotopyCategory.objEquiv.symm.injective hY'
  simpa using h

/-- The image of a map of squares under a functor, with the ends of its values at 00 and 11
changed along equalities. -/
theorem HasSquareMap.map_comp_eqToHom {C C' : SSet.{u}}
    (F : C ⟶ C') {q₁ q₂ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    {r₁ r₂ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C') _⦋0⦌}
    {X₁ X₂ Y₁ Y₂ : C _⦋0⦌} {X₁' X₂' Y₁' Y₂' : C' _⦋0⦌}
    {φ : mk X₁ ⟶ mk X₂} {ψ : mk Y₁ ⟶ mk Y₂}
    (h : HasSquareMap q₁ q₂ φ ψ)
    (hr₁ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F).app (op ⦋0⦌) q₁ = r₁)
    (hr₂ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F).app (op ⦋0⦌) q₂ = r₂)
    (hX₁ : mk X₁' = (mapHomotopyCategory F).obj (mk X₁))
    (hX₂ : (mapHomotopyCategory F).obj (mk X₂) = mk X₂')
    (hY₁ : mk Y₁' = (mapHomotopyCategory F).obj (mk Y₁))
    (hY₂ : (mapHomotopyCategory F).obj (mk Y₂) = mk Y₂') :
    HasSquareMap r₁ r₂
      (eqToHom hX₁ ≫ (mapHomotopyCategory F).map φ ≫ eqToHom hX₂)
      (eqToHom hY₁ ≫ (mapHomotopyCategory F).map ψ ≫ eqToHom hY₂) := by
  subst hr₁ hr₂
  exact (h.map F).comp_eqToHom hX₁ hX₂ hY₁ hY₂

end HigherAlgebra.Limits
