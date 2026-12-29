module

public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.KappaClosed
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import LeanFormalizations.Quasicategories.CardinalSmallness

/-!
# Colimits of one shape in an ∞-category

For simplicial sets `K` and `C` we name two properties.

* `HasColimitsOfShape K C`: every diagram `K ⟶ C` extends to a colimit cone.
* `PreservesColimitsOfShape K F`: the map `F : C ⟶ D` sends colimit cones of shape `K` to colimit
  cones.

The shape of simplicial objects is `simplicialObjectShape`, the nerve of the opposite of the simplex
category. A colimit of this shape is a geometric realization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

/-- Every diagram of shape `K` in `C` extends to a colimit cone. -/
def HasColimitsOfShape (K C : SSet.{u}) : Prop :=
  ∀ p : K ⟶ C, ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
    simplicialJoinInl K Δ[0] ≫ c = p ∧ IsColimitDiagram c

/-- The map `F` sends colimit cones of shape `K` to colimit cones. -/
def PreservesColimitsOfShape (K : SSet.{u}) {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ F)

/-- The shape of simplicial objects, the nerve of the opposite of the simplex category. The
universe lift `AsSmall` does not change objects and maps. -/
abbrev simplicialObjectShape : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)

/-- Over a terminal simplicial set, every undercategory is terminal. -/
noncomputable def isTerminalSimplicialUndercategory {K T : SSet.{u}} (hT : IsTerminal T)
    (f : K ⟶ T) : IsTerminal (simplicialUndercategory f) := by
  refine IsTerminal.ofUniqueHom (fun Y ↦ (simplicialUndercategoryHomEquiv f Y).symm
    ⟨hT.from _, hT.hom_ext _ _⟩) fun Y a ↦ ?_
  apply (simplicialUndercategoryHomEquiv f Y).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (hT.hom_ext _ _)

/-- A quasicategory with colimits of all finite shapes is closed under `ℵ₀`-small colimits. -/
theorem isKappaClosed_aleph0 {C : SSet.{u}} [C.Quasicategory]
    (h : ∀ (K : SSet.{u}) [K.Finite], HasColimitsOfShape K C) :
    IsKappaClosed C Cardinal.aleph0.{u} := by
  refine ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} hK p ↦ ?_⟩
  have : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
  obtain ⟨c, hc, hc'⟩ := h K p
  exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩

end HigherAlgebra.Limits
