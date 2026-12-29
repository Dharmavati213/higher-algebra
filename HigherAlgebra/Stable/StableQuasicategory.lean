module

public import HigherAlgebra.Pointed.FiberSequences
public import LeanFormalizations.Quasicategories.StableQuasicategories
import HigherAlgebra.Limits.SpanExtensions
import HigherAlgebra.Limits.SquareComparison
import HigherAlgebra.Pointed.ZeroObjects

/-!
# Stable quasicategories by fiber and cofiber sequences

A quasicategory is stable if it has a zero object, every edge has a fiber and a cofiber, and fiber
sequences are the same as cofiber sequences. This file states these conditions for squares and
proves that they can be tested on the squares through one zero object, that they are invariant
under categorical equivalences, and that they pass to the opposite quasicategory.

The predicate `IsStableQuasicategory` of the library LeanFormalizations asks for all pullbacks and
pushouts. It implies the conditions used here. The converse implication is not proved in this file.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (CoherentSquare IsPointed IsZero IsInitial
  squareConeEquiv squareCoconeEquiv IsFiberSquare IsCofiberSquare IsStableQuasicategory)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- The stability conditions: there is a zero object, every edge has a fiber and a cofiber, and a
square with a zero object at the vertex 01 is a fiber sequence exactly when it is a cofiber
sequence. The predicate is meant for quasicategories. It does not contain the condition that `C`
is one. -/
@[expose] def IsStable (C : SSet.{u}) : Prop :=
  IsPointed C ∧
  (∀ f : Δ[1] ⟶ C, HasFiber f ∧ HasCofiber f) ∧
  ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) →
    (IsFiberSequence σ ↔ IsCofiberSequence σ)

section Basic

variable {C : SSet.{u}}

/-- Every edge of a stable quasicategory has a fiber. -/
theorem IsStable.hasFiber (h : IsStable C) (f : Δ[1] ⟶ C) : HasFiber f :=
  (h.2.1 f).1

/-- Every edge of a stable quasicategory has a cofiber. -/
theorem IsStable.hasCofiber (h : IsStable C) (f : Δ[1] ⟶ C) : HasCofiber f :=
  (h.2.1 f).2

/-- In a stable quasicategory, fiber sequences are the same as cofiber sequences. -/
theorem IsStable.isFiberSequence_iff_isCofiberSequence (h : IsStable C)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : IsFiberSequence σ ↔ IsCofiberSequence σ :=
  ⟨fun k => (h.2.2 σ k.1).1 k, fun k => (h.2.2 σ k.1).2 k⟩

/-- The stability conditions in terms of the fiber squares and cofiber squares of the library
LeanFormalizations, which are limit cones on cospans and colimit cocones on spans. -/
theorem isStable_iff_isFiberSquare_iff_isCofiberSquare :
    IsStable C ↔ IsPointed C ∧
      (∀ f : Δ[1] ⟶ C, (∃ p c, IsFiberSquare p c ∧ SSet.horn₂₂.ι₀₂ ≫ p = f) ∧
        ∃ p c, IsCofiberSquare p c ∧ SSet.horn₂₀.ι₀₁ ≫ p = f) ∧
      ∀ s : CoherentSquare C, IsFiberSquare (squareConeEquiv C s).1 (squareConeEquiv C s).2 ↔
        IsCofiberSquare (squareCoconeEquiv C s).1 (squareCoconeEquiv C s).2 := by
  refine and_congr_right fun _ => and_congr (forall_congr' fun f => and_congr
    (hasFiber_iff f) (hasCofiber_iff f)) ?_
  rw [coherentSquare_surjective.forall]
  refine forall_congr' fun σ => ?_
  rw [← isFiberSequence_iff_isFiberSquare, ← isCofiberSequence_iff_isCofiberSquare]
  exact ⟨fun h => ⟨fun k => (h k.1).1 k, fun k => (h k.1).2 k⟩, fun h _ => h⟩

end Basic

section Quasicategory

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- Stability can be tested on the squares through any one zero object. -/
theorem isStable_iff_of_isZero {z : C _⦋0⦌} (hz : IsZero C z) :
    IsStable C ↔
      (∀ f : Δ[1] ⟶ C,
        (∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = z ∧
          IsPullbackSquare σ ∧ squareRightEdge σ = f) ∧
        ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = z ∧
          IsPushoutSquare σ ∧ squareTopEdge σ = f) ∧
      ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = z →
        (IsPullbackSquare σ ↔ IsPushoutSquare σ) := by
  constructor
  · intro h
    refine ⟨fun f => ⟨?_, ?_⟩, fun σ hσ => ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := h.hasFiber f
      obtain ⟨τ, hτ, e, H⟩ := exists_square_of_isZero_squareRightEdge hσ.1 hz
      exact ⟨τ, hτ, (isPullbackSquare_iff_of_areHomotopic H).1 hσ.2, e⟩
    · obtain ⟨σ, hσ, rfl⟩ := h.hasCofiber f
      obtain ⟨τ, hτ, e, H⟩ := exists_square_of_isZero_squareTopEdge hσ.1 hz
      exact ⟨τ, hτ, (isPushoutSquare_iff_of_areHomotopic H).1 hσ.2, e⟩
    · subst hσ
      exact (and_congr_right_iff.1 (h.isFiberSequence_iff_isCofiberSequence σ)) hz
  · rintro ⟨h, h'⟩
    refine ⟨⟨z, hz⟩, fun f => ⟨?_, ?_⟩, fun σ hσ => ?_⟩
    · obtain ⟨σ, rfl, hp, e⟩ := (h f).1
      exact ⟨σ, ⟨hz, hp⟩, e⟩
    · obtain ⟨σ, rfl, hp, e⟩ := (h f).2
      exact ⟨σ, ⟨hz, hp⟩, e⟩
    · obtain ⟨τ, hτ, -, H⟩ := exists_square_of_isZero_squareRightEdge hσ hz
      exact and_congr_right fun _ => (isPullbackSquare_iff_of_areHomotopic H).trans
        ((h' τ hτ).trans (isPushoutSquare_iff_of_areHomotopic H).symm)

private theorem IsStable.of_equivalence {F : C ⟶ D} {G : D ⟶ C}
    (hF : SSet.categoricalEquivalences F) (hG : AreHomotopic (G ≫ F) (𝟙 D)) (h : IsStable C) :
    IsStable D := by
  have back {K : SSet.{u}} (k : K ⟶ D) : AreHomotopic ((k ≫ G) ≫ F) k := by
    have := hG.comp_left k
    rwa [Category.comp_id, ← Category.assoc] at this
  refine ⟨?_, fun f => ⟨?_, ?_⟩, fun σ _ => ?_⟩
  · obtain ⟨z, hz⟩ := h.1
    exact ⟨_, (isZero_app_iff_of_categoricalEquivalences hF z).2 hz⟩
  · obtain ⟨σ, hσ, e⟩ := h.hasFiber (f ≫ G)
    obtain ⟨τ, hτ, H⟩ := exists_areHomotopic_squareRightEdge_eq (σ ≫ F) (f := f) (by
      have := back f
      rwa [← e] at this)
    exact ⟨τ, (isFiberSequence_iff_of_areHomotopic H).1
      ((isFiberSequence_comp_iff_of_categoricalEquivalences hF σ).2 hσ), hτ⟩
  · obtain ⟨σ, hσ, e⟩ := h.hasCofiber (f ≫ G)
    obtain ⟨τ, hτ, H⟩ := exists_areHomotopic_squareTopEdge_eq (σ ≫ F) (f := f) (by
      have := back f
      rwa [← e] at this)
    exact ⟨τ, (isCofiberSequence_iff_of_areHomotopic H).1
      ((isCofiberSequence_comp_iff_of_categoricalEquivalences hF σ).2 hσ), hτ⟩
  · rw [← isFiberSequence_iff_of_areHomotopic (back σ),
      ← isCofiberSequence_iff_of_areHomotopic (back σ),
      isFiberSequence_comp_iff_of_categoricalEquivalences hF,
      isCofiberSequence_comp_iff_of_categoricalEquivalences hF]
    exact h.isFiberSequence_iff_isCofiberSequence _

/-- Stability is invariant under categorical equivalences. -/
theorem isStable_iff_of_categoricalEquivalences {F : C ⟶ D}
    (hF : SSet.categoricalEquivalences F) : IsStable C ↔ IsStable D := by
  obtain ⟨G, h, h'⟩ := (SSet.categoricalEquivalences_iff_exists_inverse F).1 hF
  have hG : SSet.categoricalEquivalences G :=
    (SSet.categoricalEquivalences_iff_exists_inverse G).2 ⟨F, h', h⟩
  exact ⟨.of_equivalence hF ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h'),
    .of_equivalence hG ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h)⟩

private theorem IsStable.op (h : IsStable C) : IsStable C.op := by
  refine ⟨?_, fun g => ?_, fun τ _ => ?_⟩
  · obtain ⟨z, hz⟩ := h.1
    exact ⟨_, (isZero_op_iff z).2 hz⟩
  · obtain ⟨f, rfl⟩ := oppositeEdge_surjective g
    obtain ⟨σ, hσ, e⟩ := h.hasFiber f
    obtain ⟨τ, hτ, e'⟩ := h.hasCofiber f
    exact ⟨⟨oppositeSquare τ, (isFiberSequence_oppositeSquare_iff τ).2 hτ,
        (squareRightEdge_oppositeSquare τ).trans (congrArg oppositeEdge e')⟩,
      oppositeSquare σ, (isCofiberSequence_oppositeSquare_iff σ).2 hσ,
        (squareTopEdge_oppositeSquare σ).trans (congrArg oppositeEdge e)⟩
  · obtain ⟨σ, rfl⟩ := oppositeSquare_surjective τ
    rw [isFiberSequence_oppositeSquare_iff, isCofiberSequence_oppositeSquare_iff]
    exact (h.isFiberSequence_iff_isCofiberSequence σ).symm

/-- A quasicategory is stable exactly when its opposite is stable. -/
theorem isStable_op_iff : IsStable C.op ↔ IsStable C := by
  have : C.op.Quasicategory := quasicategory_op
  have : C.op.op.Quasicategory := quasicategory_op
  let F : C.op.op ⟶ C := (SSet.opFunctorCompOpFunctorIso.app C).hom
  exact ⟨fun h => (isStable_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso F)).1 h.op, .op⟩

end Quasicategory

section Shared

variable {C : SSet.{u}}

/-- The cospan with a given first leg and a second leg that starts at an initial vertex. -/
private theorem exists_cospan {z : C _⦋0⦌} (hz : IsInitial C z) (f : Δ[1] ⟶ C) :
    ∃ p : (Λ[2, 2] : SSet.{u}) ⟶ C, SSet.horn₂₂.ι₀₂ ≫ p = f ∧
      p.app (op ⦋0⦌) (SSet.horn.const 0 2 1 (op ⦋0⦌)) = z := by
  obtain ⟨e, h₁, h₀⟩ := hz.exists_hom (C.δ 0 (SSet.yonedaEquiv f))
  have w : SSet.stdSimplex.δ (0 : Fin 2) ≫ f =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, h₀]
  refine ⟨SSet.horn₂₂.isPushout.desc f (SSet.yonedaEquiv.symm e) w,
    SSet.horn₂₂.isPushout.inl_desc _ _ _, ?_⟩
  have h := SSet.stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e) (1 : Fin 2)
  rw [Equiv.apply_symm_apply, h₁, ← SSet.horn₂₂.isPushout.inr_desc f _ w,
    ← Category.assoc, SSet.yonedaEquiv_comp] at h
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) h
  exact SSet.stdSimplex.obj₀Equiv.injective rfl

/-- A pointed quasicategory with all pullbacks and pushouts, in which pullback squares are the same
as pushout squares, satisfies the stability conditions. -/
theorem IsStable.of_isStableQuasicategory (h : IsStableQuasicategory C) : IsStable C := by
  obtain ⟨z, hz⟩ := h.pointed
  refine isStable_iff_isFiberSquare_iff_isCofiberSquare.2
    ⟨⟨z, hz⟩, fun f => ⟨?_, ?_⟩, coherentSquare_surjective.forall.2 fun σ => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := exists_cospan hz.1 f
    obtain ⟨c, hc⟩ := h.hasPullbacks p
    exact ⟨p, c, ⟨hz, hc⟩, hp⟩
  · obtain ⟨p, hp, rfl⟩ := Span.exists_span f hz.2
    obtain ⟨c, hc⟩ := h.hasPushouts p
    exact ⟨p, c, ⟨hz, hc⟩, hp⟩
  · have hσ := h.isPullbackSquare_iff_isPushoutSquare (coherentSquare σ)
    obtain ⟨h₁, h₂, -, -⟩ := squareComparison σ
    rw [← isFiberSequence_iff_isFiberSquare, ← isCofiberSequence_iff_isCofiberSquare]
    exact and_congr_right fun _ => h₁.trans (hσ.trans h₂.symm)

end Shared

end HigherAlgebra.Stable
