module

public import HigherToposTheory.Chapter5.StronglySaturatedClasses

/-!
# Quasisaturated collections of edges

A collection of edges of a simplicial set is quasisaturated when it contains the equivalences, has
the two out of three property and is stable under pushouts. Such collections are closed under
arbitrary intersections, so every collection of edges generates a smallest quasisaturated one. In a
quasicategory with small colimits, a quasisaturated collection is strongly saturated exactly when
it is stable under small colimits in the category of arrows.
-/

@[expose] public section

open CategoryTheory MonoidalCategory SSet HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
open scoped Simplicial

universe w u

namespace HigherAlgebra.Localization

/-- A collection of edges that contains the equivalences, has the two out of three property for
every 2-simplex and is stable under pushouts. -/
structure IsQuasisaturated {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Prop where
  /-- Every equivalence belongs to the collection. -/
  mem_of_isEquivalenceEdge : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, IsEquivalenceEdge f → f ∈ S
  /-- If two edges of a 2-simplex belong to the collection, then so does the third. -/
  twoOfThree : HasTwoOfThree S
  /-- The right edge of a pushout square belongs to the collection if the left edge does. -/
  right_mem_of_isPushoutSquare : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ →
    squareLeftEdge σ ∈ S → squareRightEdge σ ∈ S

/-- The smallest quasisaturated collection that contains `S`. -/
def quasisaturation {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    Set ((Δ[1] : SSet.{u}) ⟶ C) :=
  ⋂₀ {U | IsQuasisaturated U ∧ S ⊆ U}

variable {C : SSet.{u}}

/-- An intersection of quasisaturated collections is quasisaturated. The family may be empty. -/
theorem IsQuasisaturated.sInter {F : Set (Set ((Δ[1] : SSet.{u}) ⟶ C))}
    (hF : ∀ S ∈ F, IsQuasisaturated S) : IsQuasisaturated (⋂₀ F) where
  mem_of_isEquivalenceEdge f hf S hS := (hF S hS).mem_of_isEquivalenceEdge f hf
  twoOfThree σ :=
    ⟨fun a b S hS => ((hF S hS).twoOfThree σ).1 (a S hS) (b S hS),
      fun a b S hS => ((hF S hS).twoOfThree σ).2.1 (a S hS) (b S hS),
      fun a b S hS => ((hF S hS).twoOfThree σ).2.2 (a S hS) (b S hS)⟩
  right_mem_of_isPushoutSquare σ hσ a S hS :=
    (hF S hS).right_mem_of_isPushoutSquare σ hσ (a S hS)

/-- The generated collection is the least quasisaturated collection that contains `S`. -/
theorem isLeast_quasisaturation (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsLeast {U | IsQuasisaturated U ∧ S ⊆ U} (quasisaturation S) :=
  ⟨⟨.sInter fun _ hU => hU.1, fun _ hf _ hU => hU.2 hf⟩, fun _ hU => Set.sInter_subset_of_mem hU⟩

/-- In a quasicategory with small colimits, the strongly saturated collections are the
quasisaturated ones that are stable under small colimits in the category of arrows. -/
theorem isStronglySaturatedClass_iff_isQuasisaturated [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsStronglySaturatedClass.{u, w} S ↔
      IsQuasisaturated S ∧ IsStableUnderSmallColimits.{w, u} (arrowObjectProperty S) :=
  ⟨fun h => ⟨⟨fun _ hf => h.mem_of_isEquivalenceEdge hC hf, h.twoOfThree,
      (isStableUnderPushouts_iff_left_right S).1 h.stableUnderPushouts⟩,
      h.stableUnderSmallColimits⟩,
    fun ⟨h, hc⟩ => ⟨(isStableUnderPushouts_iff_left_right S).2 h.right_mem_of_isPushoutSquare, hc,
      h.twoOfThree⟩⟩

end HigherAlgebra.Localization
