module

public import HigherAlgebra.Stable.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter6.ProductLimits

/-!
# Products of stable quasicategories

Zero objects, pullback squares and pushout squares in a product of quasicategories are the same as
families of zero objects, pullback squares and pushout squares in the factors. So a product of
stable quasicategories is stable, and a functor to it is exact exactly when all its components are
exact.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Pointed
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {ι : Type u} {C : ι → SSet.{u}}

/-- An object of a product is a zero object exactly when all its components are zero objects. -/
theorem isZero_pi_iff (x : (∏ᶜ C) _⦋0⦌) :
    IsZero (∏ᶜ C) x ↔ ∀ i, IsZero (C i) ((Pi.π C i).app (op ⦋0⦌) x) :=
  (and_congr (isInitial_pi_iff x) (isFinal_pi_iff x)).trans forall_and.symm

/-- A square in a product is a pushout square exactly when all its components are pushout
squares. -/
theorem isPushoutSquare_pi_iff (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ∏ᶜ C) :
    IsPushoutSquare σ ↔ ∀ i, IsPushoutSquare (σ ≫ Pi.π C i) :=
  isColimitDiagram_pi_iff (horn20RightConeIsoSquare.hom ≫ σ)

variable [∀ i, (C i).Quasicategory]

/-- A square in a product of quasicategories is a pullback square exactly when all its components
are pullback squares. -/
theorem isPullbackSquare_pi_iff (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ∏ᶜ C) :
    IsPullbackSquare σ ↔ ∀ i, IsPullbackSquare (σ ≫ Pi.π C i) :=
  isLimitDiagram_pi_iff (fun _ => inferInstance) (horn22LeftConeIsoSquare.hom ≫ σ)

/-- A square in a product of quasicategories is a fiber sequence exactly when all its components
are fiber sequences. -/
theorem isFiberSequence_pi_iff (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ∏ᶜ C) :
    IsFiberSequence σ ↔ ∀ i, IsFiberSequence (σ ≫ Pi.π C i) := by
  rw [IsFiberSequence, isZero_pi_iff, isPullbackSquare_pi_iff, ← forall_and]
  rfl

/-- A product of stable quasicategories is stable. -/
theorem IsStable.pi (h : ∀ i, IsStable (C i)) : IsStable (∏ᶜ C) := by
  have := quasicategory_pi_of_factors (C := C) fun _ => inferInstance
  refine isStable_iff_admitsPullbacks_and_admitsPushouts.2 ⟨?_, fun p => ?_, ?_, fun σ => ?_⟩
  · choose z hz using fun i => (h i).1
    let t : (Δ[0] : SSet.{u}) ⟶ ∏ᶜ C := Pi.lift fun i => SSet.const (z i)
    refine ⟨SSet.yonedaEquiv t, (isZero_pi_iff _).2 fun i => ?_⟩
    rw [← SSet.yonedaEquiv_comp, Pi.lift_comp_π, SSet.yonedaEquiv_const]
    exact hz i
  · exact exists_isLimitDiagram_pi (fun _ => inferInstance) p fun i => (h i).admitsPullbacks _
  · exact (admitsPushouts_iff_exists_isInfinityColimit _).2 fun p =>
      exists_isInfinityColimit_pi p fun i => (h i).exists_isInfinityColimit _
  · rw [isPullbackSquare_pi_iff, isPushoutSquare_pi_iff]
    exact forall_congr' fun i => (h i).isPushoutSquare_iff_isPullbackSquare _

/-- A functor to a product of quasicategories is exact exactly when all its components are
exact. -/
theorem isExact_pi_iff {D : SSet.{u}} (F : D ⟶ ∏ᶜ C) :
    IsExact F ↔ ∀ i, IsExact (F ≫ Pi.π C i) := by
  refine ⟨fun h i => ⟨fun x hx => (isZero_pi_iff _).1 (h.isZero_app hx) i, fun σ hσ => ?_⟩,
    fun h => ⟨fun x hx => (isZero_pi_iff _).2 fun i => (h i).isZero_app hx,
      fun σ hσ => (isFiberSequence_pi_iff _).2 fun i => ?_⟩⟩
  · rw [← Category.assoc]
    exact (isFiberSequence_pi_iff _).1 (h.isFiberSequence_comp hσ) i
  · rw [Category.assoc]
    exact (h i).isFiberSequence_comp hσ

end HigherAlgebra.Stable
