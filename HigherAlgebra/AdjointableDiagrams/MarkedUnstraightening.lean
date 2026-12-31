module

public import HigherToposTheory.Chapter3.MarkedStraighteningEquivalenceCriterion
public import HigherToposTheory.Chapter3.MarkedStraighteningQuillenEquivalence
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import HigherToposTheory.Chapter3.EnrichedModel.OrdinaryEnrichedDiagrams
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter3.MarkedDiagramSimplicialModel

/-!
# Unstraightening and the projective model of marked diagrams

For HA 4.7.4.17 the Cartesian classification uses two comparisons. Unstraightening in
HTT 3.2.0.1 takes marked simplicial presheaves on `B` to the Cartesian slice. Projective
restriction for the full ambient model in corrected HTT 4.2.4.4 uses enriched diagrams on
the enriched opposite of `B`. We give the first comparison on the actual bifibrant nerves
and compare the sharp mapping spaces and bifibrancy in the two diagram models.
-/

public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory MonoidalCategory Limits Opposite
open HigherToposTheory.MarkedSimplicialPresheafDiagram HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.NativeCoherentOpposite (O)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MarkedSSet.sharpOrdinaryEnrichment sharpDiagramOrdinaryEnrichment
  MarkedSSet.sharpSliceOrdinaryEnrichment

/-- Enriched marked unstraightening induces a categorical equivalence of bifibrant nerves
for each geometric equivalence of labels. The model structures work for all labels at once. -/
theorem exists_markedUnstraighteningNerveEquivalence :
    ∃ (slice : ∀ S : SSet.{u}, ModelCategory (MarkedSSetOver S))
      (projective : ∀ B : SmallSimplicialCategory.{u},
        ModelCategory (MarkedSimplicialPresheafDiagram B)),
      ∀ (S : SSet.{u}) (B : SmallSimplicialCategory.{u}),
        letI := slice S
        letI := projective B
        ∃ (hCS : cofibrations (MarkedSSetOver S) = MarkedSSet.cofibrationsOver S)
          (hWS : weakEquivalences (MarkedSSetOver S) = MarkedSSet.cartesianEquivalences S)
          (hCB : cofibrations (MarkedSimplicialPresheafDiagram B) = projectiveCofibrations B)
          (hWB : weakEquivalences (MarkedSimplicialPresheafDiagram B) = projectiveWeakEquivalences B)
          (_ : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B),
          ∀ φ : coherentRealization.obj S ⟶ B, SimplicialFunctor.IsGeometricEquivalence φ →
            SSet.categoricalEquivalences
              (bifibrantRightNerveMap (isQuillenAdjunction_enriched φ hCS hWS hCB hWB)
                (MarkedSSet.isCofibrant_markedSSetOver S hCS)) := by
  obtain ⟨slice, projective, q, hCS, hWS, -, hCB, hWB, hFB, -, he⟩ :=
    exists_originalMarkedStraighteningQuillenEquivalence.{u}
  refine ⟨slice, projective, fun S B ↦ ?_⟩
  let := slice S
  let := projective B
  refine ⟨hCS S, hWS S, hCB B, hWB B, hFB B, fun φ hφ ↦ ?_⟩
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
  apply (markedStraightening_quillenEquivalence_iff_bifibrantNerveEquivalence
    φ (hCS S) (hWS S) (hCB B) (hWB B) (hFB B)).1
  apply (IsQuillenAdjunction.left_isEquivalence_iff_criterion _).1
  exact he S B φ hφ

variable {B : SmallSimplicialCategory.{u}}

local notation "D" => MarkedSimplicialPresheafDiagram B

/-- Send a marked presheaf to its enriched functor. Both sharp mapping spaces are the
same end of the component mapping spaces. -/
def markedDiagramComparison (B : SmallSimplicialCategory.{u}) :
    EnrichedFunctor SSet.{u} (MarkedSimplicialPresheafDiagram B)
      (EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u}) where
  obj := (toEnrichedFunctorDiagram B).obj
  map F G := 𝟙 (diagramSharpMap F G)
  map_id F := by
    refine (Category.comp_id (eId SSet.{u} F)).trans ?_
    apply diagramSharpMap_hom_ext (F := F) (G := F)
    intro x
    exact (diagramSharpMapId_proj F x).trans
      (EnrichedFunctorCategory.diagram_eId_π ((toEnrichedFunctorDiagram B).obj F) (op x)).symm
  map_comp F G H := by
    refine (Category.comp_id (eComp SSet.{u} F G H)).trans ?_
    erw [id_tensorHom_id, Category.id_comp]
    apply diagramSharpMap_hom_ext (F := F) (G := H)
    intro x
    exact (diagramSharpMapComp_proj F G H x).trans
      (EnrichedFunctorCategory.diagram_eComp_π ((toEnrichedFunctorDiagram B).obj F)
        ((toEnrichedFunctorDiagram B).obj G) ((toEnrichedFunctorDiagram B).obj H) (op x)).symm

/-- On objects the comparison is the functor of the ordinary diagram equivalence. -/
theorem markedDiagramComparison_obj (F : D) :
    (markedDiagramComparison B).obj F = (toEnrichedFunctorDiagram B).obj F := by
  unfold markedDiagramComparison
  rfl

/-- The comparison is an isomorphism on every mapping simplicial set. -/
theorem isIso_markedDiagramComparison_map (F G : D) :
    IsIso ((markedDiagramComparison B).map F G) :=
  inferInstanceAs (IsIso (𝟙 (diagramSharpMap F G)))

variable [ModelCategory MarkedSSet.{u}] [ModelCategory (MarkedSimplicialPresheafDiagram B)]
  (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
  (P : ProjectiveModel (O B) MarkedSSet.sharpEnrichedTensors)
  (hFB : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B)
  (hWB : weakEquivalences (MarkedSimplicialPresheafDiagram B) = projectiveWeakEquivalences B)

include hC hW P hFB in
private theorem fibrations_markedDiagramComparison :
    letI := P.model
    fibrations D =
      (fibrations (EnrichedFunctorCategory SSet.{u} (O B) MarkedSSet.{u})).inverseImage
        (toEnrichedFunctorDiagram B) := by
  let := P.model
  have hf : fibrations MarkedSSet.{u} =
      (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp := by
    rw [← trivialCofibrations_rlp]
    change (cofibrations MarkedSSet.{u} ⊓ weakEquivalences MarkedSSet.{u}).rlp = _
    rw [hC, hW, inf_comm]
  rw [hFB, P.fibrations_eq]
  ext F G f
  change (∀ b : B, (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
    (component f b)) ↔ ∀ b : Bᵒᵖ, fibrations MarkedSSet.{u}
      (EnrichedFunctorCategory.component ((toEnrichedFunctorDiagram B).map f) b)
  simp only [hf, toEnrichedFunctorDiagram_map_component]
  exact ⟨fun h b ↦ h b.unop, fun h b ↦ h (op b)⟩

include hW P hWB in
private theorem weakEquivalences_markedDiagramComparison :
    letI := P.model
    weakEquivalences D =
      (weakEquivalences (EnrichedFunctorCategory SSet.{u} (O B) MarkedSSet.{u})).inverseImage
        (toEnrichedFunctorDiagram B) := by
  let := P.model
  rw [hWB, P.weakEquivalences_eq]
  ext F G f
  change (∀ b : B, MarkedSSet.absoluteCartesianEquivalences (component f b)) ↔
    ∀ b : Bᵒᵖ, weakEquivalences MarkedSSet.{u}
      (EnrichedFunctorCategory.component ((toEnrichedFunctorDiagram B).map f) b)
  simp only [hW, toEnrichedFunctorDiagram_map_component]
  exact ⟨fun h b ↦ h b.unop, fun h b ↦ h (op b)⟩

include hC hW hFB hWB in
/-- The marked presheaves used for unstraightening are bifibrant exactly when their images
are projectively bifibrant diagrams in the full ambient model used for restriction. -/
theorem bifibrant_markedDiagramComparison_iff (F : D) :
    letI := P.model
    (IsCofibrant F ∧ IsFibrant F) ↔
      bifibrantDiagrams (O B) (⊤ : ObjectProperty MarkedSSet.{u})
        ((markedDiagramComparison B).obj F) := by
  let := P.model
  let : ModelCategory (EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u}) := P.model
  let U := toEnrichedFunctorDiagram B
  have hf := fibrations_markedDiagramComparison hC hW P hFB
  have hw := weakEquivalences_markedDiagramComparison hW P hWB
  have ht : trivialFibrations D =
      (trivialFibrations (EnrichedFunctorCategory SSet.{u} (O B) MarkedSSet.{u})).inverseImage U := by
    simp only [trivialFibrations, hf, hw, MorphismProperty.inverseImage_inf, U]
  have : (trivialFibrations (EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u})).RespectsIso := by
    rw [← cofibrations_rlp]
    infer_instance
  have hc (X Y : D) (i : X ⟶ Y) : cofibrations D i ↔
      cofibrations (EnrichedFunctorCategory SSet.{u} (O B) MarkedSSet.{u}) (U.map i) := by
    rw [← trivialFibrations_llp, ← trivialFibrations_llp, ht]
    exact UnitCopower.inverseImage_llp_iff U.asEquivalence
      (trivialFibrations (EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u})) i
  have h₁ : IsCofibrant F ↔ IsCofibrant (U.obj F) := by
    rw [isCofibrant_iff_of_isInitial (initial.to F) initialIsInitial,
      isCofibrant_iff_of_isInitial (U.map (initial.to F)) (initialIsInitial.isInitialObj U),
      cofibration_iff, cofibration_iff]
    exact hc _ _ _
  have h₂ : IsFibrant F ↔ IsFibrant (U.obj F) := by
    rw [isFibrant_iff_of_isTerminal (terminal.from F) terminalIsTerminal,
      isFibrant_iff_of_isTerminal (U.map (terminal.from F)) (terminalIsTerminal.isTerminalObj U),
      fibration_iff, fibration_iff, hf]
    rfl
  exact ⟨fun h ↦ ⟨fun _ ↦ trivial, h₁.1 h.1, h₂.1 h.2⟩,
    fun h ↦ ⟨h₁.2 h.2.1, h₂.2 h.2.2⟩⟩

end

end HigherAlgebra.AdjointableDiagrams
