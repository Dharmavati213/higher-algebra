module

public import HigherToposTheory.Chapter3.MarkedSharpEnrichment
public import HigherToposTheory.Chapter4.CatInfinityMarkedSimplicialModel
public import HigherToposTheory.Chapter4.StrictEnrichedSupportedChunkCover
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
import all HigherToposTheory.Chapter3.MarkedPresentability
import HigherToposTheory.Chapter4.OriginalModelSmallColimits
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison

/-!
# Marked diagrams and functors into the ∞-category of small ∞-categories

The sharp enrichment of marked simplicial sets has two descriptions of its bifibrant nerve.
We identify the one used in projective restriction with `catInfinity`. This yields the
comparison for the whole absolute marked model, the ambient case of corrected HTT 4.2.4.4
(Hub #3400). The comparison applies before imposing any further conditions on the diagrams.

For HA 4.7.4.17 one uses the identity of the coherent realization and the isomorphism
from the realization of the opposite to the enriched opposite of the realization. Identifying
the images of the doubly marked fibrations under straightening is a separate step.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty HigherToposTheory SSet
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.JoyalBergner
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

noncomputable section

attribute [local instance] MarkedSSet.sharpOrdinaryEnrichment kanQuillenModelCategory

section

variable [ModelCategory MarkedSSet.{u}]
  (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hF : ∀ X : MarkedSSet.{u}, IsFibrant X ↔ X.obj.Quasicategory ∧
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
      e ∈ X.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct)

/-- The coefficient nerve of the ambient restriction is the ∞-category of small ∞-categories. -/
def markedBifibrantNerveIso :
    enrichedNerve (StrictSimplicialDiagrams.bifibrantObjects
      (⊤ : ObjectProperty MarkedSSet.{u})).FullSubcategory ≅ catInfinity.{u} :=
  OriginalOrdinaryStrictModelComparison.ambientNerveIso.{u, u + 1, u}
    (A := MarkedSSet.{u}) ≪≫ (CatInfinityMarkedModel.nerveIso hC hF).symm

variable {C : SmallSimplicialCategory.{u}} (P : ProjectiveModel C MarkedSSet.sharpEnrichedTensors)
  {S : SSet.{u}} (f : coherentRealization.obj S ⟶ C)

/-- Restrict projectively bifibrant marked diagrams along the chosen realization map and
identify the target via the sharp nerve. -/
@[expose]
def markedProjectiveComparison :
    letI := P.model
    enrichedNerve (bifibrantDiagrams C (⊤ : ObjectProperty MarkedSSet.{u})).FullSubcategory ⟶
      functorSimplicialSet (SSet.uliftFunctor.{u + 1, u}.obj S) catInfinity.{u} :=
  projectiveBifibrantRestriction C MarkedSSet.sharpEnrichedTensors
    MarkedSSet.sharpEnrichedCotensors P ⊤ f ≫
      ((ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).mapIso (markedBifibrantNerveIso hC hF)).hom

/-- The comparison is a categorical equivalence along every Bergner weak equivalence
out of a coherent realization, for any projective model on these diagrams. -/
theorem markedProjectiveComparison_categoricalEquivalence
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
    (hf : bergnerWeakEquivalences f) :
    categoricalEquivalences (markedProjectiveComparison hC hF P f) := by
  let : IsLocallyPresentable.{u} MarkedSSet.{u} := MarkedSSet.isLocallyPresentable
  obtain ⟨I, J, hI, hJ, hi, hj⟩ := OriginalModelSmallColimits.exists_absoluteModel_generators hC hW
  obtain ⟨B, -, hBC, hBW, -⟩ := exists_bergnerModelCategory_quillenEquivalence.{u}
  let := B
  have h := projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient
    C MarkedSSet.sharpEnrichedTensors MarkedSSet.sharpEnrichedCotensors
    (MarkedSSet.sharpEnrichedTensors_isModelCompatible hC hW)
    P I J hi hj hBC hBW f hf
  let e := (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).mapIso (markedBifibrantNerveIso hC hF)
  have he := categoricalEquivalences.of_isIso e.hom
  exact categoricalEquivalences.comp_mem _ _
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 h) he

end

/-- A single absolute marked model supplies the comparisons for every small index. In
particular one can use the identity and the coherent realization opposite isomorphism. -/
theorem exists_markedProjectiveComparison :
    ∃ M : ModelCategory MarkedSSet.{u}, letI := M
      ∃ (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
        (_ : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
        (hF : ∀ X : MarkedSSet.{u}, IsFibrant X ↔ X.obj.Quasicategory ∧
          ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
            e ∈ X.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct),
        ∀ C : SmallSimplicialCategory.{u},
          ∃ P : ProjectiveModel C MarkedSSet.sharpEnrichedTensors,
            ∀ (S : SSet.{u}) (e : coherentRealization.obj S ≅ C),
              categoricalEquivalences (markedProjectiveComparison hC hF P e.hom) := by
  obtain ⟨M, G, hC, hW, -, hF, -, hL, hI, hG, hi, hg, -⟩ :=
    CatInfinityMarkedModel.exists_absoluteSimplicialModelNerveIso.{u}
  let := M
  refine ⟨M, hC, hW, hF, fun C ↦ ?_⟩
  let P := projectiveModel C MarkedSSet.sharpEnrichedTensors MarkedSSet.sharpEnrichedCotensors
    (MarkedSSet.sharpEnrichedTensors_isModelCompatible hC hW)
    MarkedSSet.cofibrationGenerators G hi hg
  refine ⟨P, fun S e ↦ markedProjectiveComparison_categoricalEquivalence hC hF P e.hom hW ?_⟩
  obtain ⟨B, -, -, hBW, -⟩ := exists_bergnerModelCategory_quillenEquivalence.{u}
  let := B
  rw [← hBW]
  exact (weakEquivalences _).of_isIso _

end

end HigherAlgebra.AdjointableDiagrams
