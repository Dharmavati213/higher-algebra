module

public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

/-!
# Exact functors

A functor is exact if it preserves zero objects and fiber sequences. For a functor `F` between
stable quasicategories this is equivalent to preservation of all finite limits, and also to
preservation of all finite colimits.

Exactness passes to the opposite functor, so it is enough to treat colimits. A pushout square of the
source is a pullback square, which is the second square of a prism whose other two squares are
fiber sequences. An exact functor preserves these two squares, and they are cofiber sequences in the
target. By the pasting law the image of the given square is a pushout square. A functor that
preserves initial objects and pushouts preserves all finite colimits.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsZero IsInitial)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {B C D : SSet.{u}}

/-- A functor is exact if it preserves zero objects and fiber sequences. -/
@[expose] def IsExact (F : C ⟶ D) : Prop :=
  (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ → IsFiberSequence (σ ≫ F)

/-- The identity functor is exact. -/
theorem IsExact.id (C : SSet.{u}) : IsExact (𝟙 C) :=
  ⟨fun _ h => h, fun σ h => by rwa [Category.comp_id]⟩

/-- A composite of exact functors is exact. -/
theorem IsExact.comp {F : B ⟶ C} {G : C ⟶ D} (hF : IsExact F) (hG : IsExact G) :
    IsExact (F ≫ G) :=
  ⟨fun x h => hG.1 _ (hF.1 x h), fun σ h => by
    rw [← Category.assoc]; exact hG.2 _ (hF.2 σ h)⟩

variable [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}

/-- In a pointed quasicategory every initial object is a zero object. -/
theorem isZero_of_isInitial (hC : IsPointed C) {x : C _⦋0⦌} (hx : IsInitial C x) :
    IsZero C x := by
  obtain ⟨z, hz⟩ := hC
  obtain ⟨s⟩ := ((SimplicialMap.isHInitial_iff_isInitial x).2 hx).isInitial_homotopyCategory
  obtain ⟨t⟩ := ((SimplicialMap.isHInitial_iff_isInitial z).2 hz.1).isInitial_homotopyCategory
  exact isZero_of_nonempty_iso hz ⟨t.uniqueUpToIso s⟩

omit [C.Quasicategory] [D.Quasicategory] in
/-- An exact functor between stable quasicategories preserves cofiber sequences. -/
theorem IsExact.isCofiberSequence_comp (hC : IsStable C) (hD : IsStable D) (hF : IsExact F)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ) : IsCofiberSequence (σ ≫ F) :=
  (hD.isFiberSequence_iff_isCofiberSequence _).1
    (hF.2 σ ((hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ))

omit [C.Quasicategory] [D.Quasicategory] in
private theorem oppositeSquare_comp (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    oppositeSquare σ ≫ SSet.opFunctor.map F = oppositeSquare (σ ≫ F) := by
  simp [oppositeSquare]

/-- A functor between stable quasicategories is exact exactly when its opposite is exact. -/
theorem isExact_op_iff (hC : IsStable C) (hD : IsStable D) :
    IsExact (SSet.opFunctor.map F) ↔ IsExact F := by
  constructor
  · refine fun h => ⟨fun x hx => (isZero_op_iff _).1 (h.1 _ ((isZero_op_iff x).2 hx)),
      fun σ hσ => ?_⟩
    have := h.2 (oppositeSquare σ) ((isFiberSequence_oppositeSquare_iff σ).2
      ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ))
    rw [oppositeSquare_comp, isFiberSequence_oppositeSquare_iff] at this
    exact (hD.isFiberSequence_iff_isCofiberSequence _).2 this
  · refine fun h => ⟨fun x hx => ?_, fun τ hτ => ?_⟩
    · obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective x
      exact (isZero_op_iff _).2 (h.1 y ((isZero_op_iff y).1 hx))
    · obtain ⟨σ, rfl⟩ := oppositeSquare_surjective τ
      rw [oppositeSquare_comp, isFiberSequence_oppositeSquare_iff]
      exact h.isCofiberSequence_comp hC hD ((isFiberSequence_oppositeSquare_iff σ).1 hτ)

/-- An exact functor between stable quasicategories preserves pushout squares. -/
theorem IsExact.isPushoutSquare_comp (hC : IsStable C) (hD : IsStable D) (hF : IsExact F)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPushoutSquare σ) : IsPushoutSquare (σ ≫ F) := by
  obtain ⟨P, rfl, hl, ho⟩ := exists_prism_isFiberSequence
    ((hC.isPushoutSquare_iff_isPullbackSquare σ).1 hσ) (hC.hasFiber _)
  have hl' := ((hD.isFiberSequence_iff_isCofiberSequence _).1 (hF.2 _ hl)).2
  have ho' := ((hD.isFiberSequence_iff_isCofiberSequence _).1 (hF.2 _ ho)).2
  rw [Category.assoc] at hl' ho' ⊢
  exact (isPushoutSquare_right_iff_outer_of_left (P ≫ F) hl').2 ho'

/-- An exact functor between stable quasicategories preserves pullback squares. -/
theorem IsExact.isPullbackSquare_comp (hC : IsStable C) (hD : IsStable D) (hF : IsExact F)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ) : IsPullbackSquare (σ ≫ F) :=
  (hD.isPushoutSquare_iff_isPullbackSquare _).1 (hF.isPushoutSquare_comp hC hD
    ((hC.isPushoutSquare_iff_isPullbackSquare σ).2 hσ))

/-- A functor between stable quasicategories preserves finite colimits exactly when it is exact. -/
theorem preservesFiniteColimits_iff_isExact (hC : IsStable C) (hD : IsStable D) :
    PreservesFiniteColimits F ↔ IsExact F := by
  rw [preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts
    hC.admitsFiniteColimits]
  constructor
  · rintro ⟨h₀, h⟩
    have hz (x) (hx : IsZero C x) := isZero_of_isInitial hD.1 (h₀ x hx.1)
    refine ⟨hz, fun σ hσ => (hD.isFiberSequence_iff_isCofiberSequence _).2 ⟨hz _ hσ.1, ?_⟩⟩
    have := h _ ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ).2
    rwa [Category.assoc] at this
  · refine fun h => ⟨fun x hx => (h.1 x (isZero_of_isInitial hC.1 hx)).1, fun q hq => ?_⟩
    have e : horn20RightConeIsoSquare.hom ≫ horn20RightConeIsoSquare.inv ≫ q = q :=
      Iso.hom_inv_id_assoc _ _
    have k := h.isPushoutSquare_comp hC hD (σ := horn20RightConeIsoSquare.inv ≫ q) (by
      rwa [IsPushoutSquare, e])
    rwa [IsPushoutSquare, ← Category.assoc, e] at k

/-- A functor between stable quasicategories preserves finite limits exactly when it is exact. -/
theorem preservesFiniteLimits_iff_isExact (hC : IsStable C) (hD : IsStable D) :
    PreservesFiniteLimits F ↔ IsExact F := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  have hC' := isStable_op_iff.2 hC
  exact (FiniteLimitColimit.preservesFiniteLimitDiagrams_iff_op hC'.admitsFiniteColimits F).trans
    ((preservesFiniteColimits_iff_isExact hC' (isStable_op_iff.2 hD)).trans (isExact_op_iff hC hD))

/-- For a functor between stable quasicategories, preservation of finite limits, preservation of
finite colimits and exactness are equivalent. -/
theorem isExact_tfae (hC : IsStable C) (hD : IsStable D) (F : C ⟶ D) :
    [PreservesFiniteLimits F, PreservesFiniteColimits F, IsExact F].TFAE := by
  tfae_have 1 ↔ 3 := preservesFiniteLimits_iff_isExact hC hD
  tfae_have 2 ↔ 3 := preservesFiniteColimits_iff_isExact hC hD
  tfae_finish

/-- A functor from a stable quasicategory preserves finite limits exactly when it is left exact,
that is, when pullback along it preserves left fibrations with a cofiltered total space. -/
theorem preservesFiniteLimits_iff_isLeftExact (hC : IsStable C) :
    PreservesFiniteLimits F ↔ IsLeftExact F :=
  have : C.op.Quasicategory := quasicategory_op
  (isLeftExact_iff_preservesFiniteLimitDiagrams
    (isStable_op_iff.2 hC).admitsFiniteColimits F).symm

/-- A functor from a stable quasicategory preserves finite colimits exactly when it is right exact,
that is, when pullback along it preserves right fibrations with a filtered total space. -/
theorem preservesFiniteColimits_iff_isRightExact (hC : IsStable C) :
    PreservesFiniteColimits F ↔ IsRightExact F :=
  (isRightExact_iff_preservesFiniteColimits
    ((FiniteLimitColimit.isKappaClosed_aleph0_iff_admitsFiniteColimits C).2
      hC.admitsFiniteColimits) F).symm

end HigherAlgebra.Stable
