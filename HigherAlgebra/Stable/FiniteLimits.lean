module

public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.SquareComparison
import HigherAlgebra.Pointed.FiberPullbacks
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction
import HigherToposTheory.Chapter6.SliceCounitSquares
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Finite limits and colimits in stable quasicategories

A stable quasicategory has all finite limits and colimits, and its pushout squares are the same as
its pullback squares. Conversely, a pointed quasicategory with these properties is stable. It
follows that the definition by fiber and cofiber sequences agrees with the predicate
`IsStableQuasicategory` of the library LeanFormalizations.

A pullback square is the second part of a prism whose other two squares are fiber sequences. In a
stable quasicategory these are cofiber sequences, and the pasting law makes the given square a
pushout square. For a pullback of `a ⟶ c ⟵ b`, take the cofiber `c ⟶ e` of `a ⟶ c`. The fiber of
the composite `b ⟶ e` is the pullback.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsStableQuasicategory
  exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open SSet (Edge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- In a stable quasicategory, every pullback square is a pushout square. -/
theorem IsStable.isPushoutSquare_of_isPullbackSquare (hC : IsStable C)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ) : IsPushoutSquare σ := by
  obtain ⟨P, rfl, hl, ho⟩ := exists_prism_isFiberSequence hσ (hC.hasFiber _)
  exact (isPushoutSquare_right_iff_outer_of_left P
    ((hC.isFiberSequence_iff_isCofiberSequence _).1 hl).2).2
    ((hC.isFiberSequence_iff_isCofiberSequence _).1 ho).2

/-- In a stable quasicategory, pushout squares are the same as pullback squares. -/
theorem IsStable.isPushoutSquare_iff_isPullbackSquare (hC : IsStable C)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : IsPushoutSquare σ ↔ IsPullbackSquare σ := by
  have : C.op.Quasicategory := quasicategory_op
  refine ⟨fun h => ?_, hC.isPushoutSquare_of_isPullbackSquare⟩
  exact (isPushoutSquare_oppositeSquare_iff σ).1
    ((isStable_op_iff.2 hC).isPushoutSquare_of_isPullbackSquare
      ((isPullbackSquare_oppositeSquare_iff σ).2 h))

/-- In a stable quasicategory, every cospan has a pullback square. -/
theorem IsStable.exists_isPullbackSquare (hC : IsStable C) {a b c : C _⦋0⦌} (ac : Edge a c)
    (bc : Edge b c) :
    ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare σ ∧ IsSquareWithSides σ xa xb ac bc := by
  obtain ⟨ρ, hρ, hρa⟩ := hC.hasCofiber (SSet.yonedaEquiv.symm ac.edge)
  obtain ⟨xa, xb, ze, ce, hs⟩ := exists_isSquareWithSides ρ
  have h : ac.edge = xa.edge := SSet.yonedaEquiv.symm.injective (hρa.symm.trans hs.left.symm)
  obtain rfl := (xa.src_eq.symm.trans (congrArg _ h.symm)).trans ac.src_eq
  obtain rfl := (xa.tgt_eq.symm.trans (congrArg _ h.symm)).trans ac.tgt_eq
  obtain ⟨be, hbe⟩ := exists_edge_of_homotopyCategory_hom (homMk bc ≫ homMk ze)
  exact exists_isPullbackSquare_of_paste ((isPullbackSquare_swap ρ).2
    ((hC.isPushoutSquare_iff_isPullbackSquare ρ).1 hρ.2))
    (hs.of_edge_eq (xb' := xb) h rfl rfl rfl).swap hbe.symm
    ((hC.hasFiber _).exists_isPullbackSquare hρ.1 ce)

/-- A stable quasicategory has pullbacks. -/
theorem IsStable.admitsPullbacks (hC : IsStable C) : AdmitsPullbacks C :=
  RTopPullbacks.admitsPullbacks_of_forall_exists_isPullbackSquare hC.exists_isPullbackSquare

private theorem IsStable.admitsFiniteColimits_op (hC : IsStable C) :
    AdmitsFiniteColimits C.op := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨z, hz⟩ := (isStable_op_iff.2 hC).1
  exact (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C.op).2
    ⟨⟨z, hz.1⟩, admitsPushouts_op_of_admitsPullbacks hC.admitsPullbacks⟩

/-- A stable quasicategory has all finite limits. -/
theorem IsStable.exists_isInfinityLimit (hC : IsStable C) {K : SSet.{u}} [K.Finite] (p : K ⟶ C) :
    ∃ c, IsInfinityLimit p c :=
  admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC.admitsFiniteColimits_op K p

/-- A stable quasicategory has all finite colimits. -/
theorem IsStable.admitsFiniteColimits (hC : IsStable C) : AdmitsFiniteColimits C := by
  have : C.op.Quasicategory := quasicategory_op
  intro K _ p
  obtain ⟨q, hq, hc⟩ := (isStable_op_iff.2 hC).admitsFiniteColimits_op K
    (p ≫ (SSet.opFunctorCompOpFunctorIso.app C).inv)
  have : C.op.op.Quasicategory := quasicategory_op
  refine ⟨q ≫ (SSet.opFunctorCompOpFunctorIso.app C).hom, ?_,
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _) q).2 hc⟩
  rw [← Category.assoc, hq, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A stable quasicategory has all finite colimits. -/
theorem IsStable.exists_isInfinityColimit (hC : IsStable C) {K : SSet.{u}} [K.Finite]
    (p : K ⟶ C) : ∃ c, IsInfinityColimit p c :=
  (admitsFiniteColimits_iff_exists_isInfinityColimit C).1 hC.admitsFiniteColimits K p

/-- A quasicategory is stable exactly when it is pointed, has pullbacks and pushouts, and its
pushout squares are the same as its pullback squares. -/
theorem isStable_iff_admitsPullbacks_and_admitsPushouts :
    IsStable C ↔ IsPointed C ∧ AdmitsPullbacks C ∧ AdmitsPushouts C ∧
      ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ ↔ IsPullbackSquare σ := by
  refine ⟨fun h => ⟨h.1, h.admitsPullbacks, fun p => h.admitsFiniteColimits _ p,
    h.isPushoutSquare_iff_isPullbackSquare⟩, fun ⟨h₀, h₁, h₂, h₃⟩ => ?_⟩
  refine .of_isStableQuasicategory ⟨inferInstance, h₀, fun p => ?_, fun p => ?_, fun s => ?_⟩
  · obtain ⟨c, hp, hc⟩ := h₁ p
    refine ⟨_, (isInfinityLimit_iff_isLimitCone p
      ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hp⟩)).1 ?_⟩
    rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  · obtain ⟨c, hc⟩ := (admitsPushouts_iff_exists_isInfinityColimit C).1 h₂ p
    exact ⟨_, (isInfinityColimit_iff_isColimitCocone p c).1 hc⟩
  · obtain ⟨σ, rfl⟩ := coherentSquare_surjective s
    obtain ⟨k₁, k₂, -, -⟩ := squareComparison σ
    exact k₁.symm.trans ((h₃ σ).symm.trans k₂)

/-- The definition of stability by fiber and cofiber sequences agrees with the definition by
pullbacks and pushouts of the library LeanFormalizations. -/
theorem isStable_iff_isStableQuasicategory : IsStable C ↔ IsStableQuasicategory C := by
  refine ⟨fun hC => ⟨inferInstance, hC.1, fun p => ?_, fun p => ?_, fun s => ?_⟩,
    .of_isStableQuasicategory⟩
  · obtain ⟨c, hc⟩ := hC.exists_isInfinityLimit p
    exact ⟨_, (isInfinityLimit_iff_isLimitCone p c).1 hc⟩
  · obtain ⟨c, hc⟩ := hC.exists_isInfinityColimit p
    exact ⟨_, (isInfinityColimit_iff_isColimitCocone p c).1 hc⟩
  · obtain ⟨σ, rfl⟩ := coherentSquare_surjective s
    obtain ⟨k₁, k₂, -, -⟩ := squareComparison σ
    exact k₁.symm.trans ((hC.isPushoutSquare_iff_isPullbackSquare σ).symm.trans k₂)

/-- A quasicategory is stable exactly when it is pointed, has all finite limits and colimits, and
its pushout squares are the same as its pullback squares. -/
theorem isStable_iff_finite_limits_and_colimits :
    IsStable C ↔ IsPointed C ∧
      (∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
        (∃ c, IsInfinityLimit p c) ∧ ∃ c, IsInfinityColimit p c) ∧
      ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ ↔ IsPullbackSquare σ := by
  refine ⟨fun h => ⟨h.1, fun K _ p => ⟨h.exists_isInfinityLimit p, h.exists_isInfinityColimit p⟩,
    h.isPushoutSquare_iff_isPullbackSquare⟩, fun ⟨h₀, h₁, h₂⟩ => ?_⟩
  refine isStable_iff_admitsPullbacks_and_admitsPushouts.2 ⟨h₀, fun p => ?_,
    (admitsPushouts_iff_exists_isInfinityColimit C).2 fun p => (h₁ _ p).2, h₂⟩
  obtain ⟨c, hc⟩ := (h₁ _ p).1
  exact ⟨_, (simplicialOvercategoryVertexEquiv p c).2,
    (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩

end HigherAlgebra.Stable
