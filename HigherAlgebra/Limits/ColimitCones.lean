module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.RelativeColimitConeKan
public import HigherToposTheory.Chapter5.PointwiseLeftKanRestriction
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Colimit cones over varying diagrams

For diagrams in a quasicategory indexed by a quasicategory, a cone is a pointwise left Kan extension
of its base exactly when it is a colimit cone. So restriction to the base is a trivial Kan fibration
from colimit cones to diagrams that have a colimit, also after restricting both sides by a condition
on the diagram.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsPointed IsZero IsFinal IsInitial)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

variable {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]

/-- A cone is a pointwise left Kan extension of its base exactly when it is a colimit. -/
theorem isPointwiseLeftKan_iff_isColimitDiagram (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    FullInclusionKanExtension.IsPointwiseLeftKan (rightConeBaseObjects K) c ↔
      IsColimitDiagram c := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (SSet.quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from C) :=
    (SSet.quasicategory_iff_innerFibration C).1 inferInstance
  have abs {J : SSet.{u}} (q : simplicialJoin J (Δ[0] : SSet.{u}) ⟶ C) :
      PointwiseKanExtension.IsRelativeColimitDiagram (terminal.from C) q ↔ IsColimitDiagram q := by
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← HigherToposTheory.isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff]
  have h := isPointwiseRelativeLeftKanExtension_rightCone_iff (terminal.from C)
    (simplicialJoinInl K Δ[0] ≫ c) (terminal.from _) c rfl (terminal.hom_ext _ _)
  rw [isRelativeColimitDiagram_terminal_iff] at h
  rw [← h]
  refine ⟨fun hc => ⟨?_, terminal.hom_ext _ _, fun x => (abs _).2 (hc x)⟩,
    fun hc x => (abs _).1 (hc.pointwise x)⟩
  rw [← rightConeBaseIso_inv_diagram K, Category.assoc]

/-- Let `M` be a condition on diagrams that implies the existence of a colimit. Restriction to the
base is a trivial Kan fibration from the colimit cones whose base satisfies `M` to the diagrams that
satisfy `M`. -/
theorem trivialKanFibrations_colimitCones
    {L : ObjectProperty ((ihom (simplicialJoin K (Δ[0] : SSet.{u}))).obj C).HomotopyCategory}
    {M : ObjectProperty ((ihom K).obj C).HomotopyCategory}
    (hL : ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      L (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ C c)) ↔ IsColimitDiagram c ∧
        M (SSet.HomotopyCategory.mk
          (SSet.functionSpaceVertexEquiv K C (simplicialJoinInl K Δ[0] ≫ c))))
    (hM : ∀ d : K ⟶ C, M (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K C d)) →
      ∃ c, simplicialJoinInl K Δ[0] ≫ c = d ∧ IsColimitDiagram c)
    {s : (HigherToposTheory.fullSubcategory _ L : SSet.{u}) ⟶
      (HigherToposTheory.fullSubcategory _ M : SSet.{u})}
    (hs : s ≫ (HigherToposTheory.fullSubcategory _ M).ι =
      (HigherToposTheory.fullSubcategory _ L).ι ≫ (pre (simplicialJoinInl K Δ[0])).app C) :
    trivialKanFibrations s := by
  let : (Δ[0] : SSet.{u}).Quasicategory :=
    (SSet.quasicategory_iff_of_isTerminal (𝟙 _) SSet.stdSimplex.isTerminalObj₀).2
      ⟨SSet.innerFibrations.of_isIso _⟩
  let : (simplicialJoin K (Δ[0] : SSet.{u})).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin K (Δ[0] : SSet.{u})
  refine trivialKanFibrations_restriction_of_isPointwiseLeftKan (rightConeBaseIso K)
    (rightConeBaseIso_hom_ι K) (fun c => ?_) (fun d hd x => ?_) hs
  · rw [isPointwiseLeftKan_iff_isColimitDiagram]; exact hL c
  · obtain ⟨c, rfl, hc⟩ := hM d hd
    refine ⟨inducedCommaCone (rightConeBaseObjects K) c x, ?_,
      (isPointwiseLeftKan_iff_isColimitDiagram c).2 hc x⟩
    rw [inducedCommaCone, linkEvaluation_inl_assoc, rightConeBaseIso_inv_diagram_assoc]

end HigherAlgebra.Limits
