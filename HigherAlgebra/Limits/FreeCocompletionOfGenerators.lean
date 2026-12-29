module
public import HigherToposTheory.Chapter5.CompactProjectiveObjects
public import HigherToposTheory.Chapter5.FreeCocompletionExistence
import HigherToposTheory.Chapter5.CorepresentedGenerators
import HigherToposTheory.Chapter5.FullSubcategoryCocompletion
import HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint
import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter5.IndAmbientArrows
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter6.EssentialImageClosure
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import HigherToposTheory.Chapter6.TopologicalLocalizations.RepresentableSubobjects
import HigherToposTheory.Chapter6.LargeUniverseToposSheaves
public section
open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.IndAmbient
open LeanFormalizations.Quasicategories (uliftJoinStdIso uliftJoinIso_naturality)
open scoped Simplicial CategoryTheory.Prod
universe u
namespace HigherAlgebra.Limits

variable {A P : SSet.{u}} [A.Quasicategory] [P.Quasicategory]

private abbrev generated (𝒦 : ObjectProperty SSet.{u + 1}) (A : SSet.{u}) : SSet.{u + 1} :=
  (fullSubcategory (printedPresheaves A) (generatedPresheafObjects 𝒦 A) : SSet.{u + 1})

omit [A.Quasicategory] in
private theorem quasicategory_generated (𝒦 : ObjectProperty SSet.{u + 1}) :
    (generated 𝒦 A).Quasicategory :=
  have : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  fullSubcategory_quasicategory _

omit [A.Quasicategory] in
private theorem isFullyFaithful_generatedYoneda (𝒦 : ObjectProperty SSet.{u + 1}) :
    SimplicialMap.IsFullyFaithful (generatedYoneda 𝒦 A) :=
  have : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  .of_comp ((generatedYoneda_ι 𝒦 A).symm ▸ printedYonedaEmbedding_isFullyFaithful A)
    (isFullyFaithful_fullSubcategory_ι _)

omit [A.Quasicategory] in
private theorem corepresentedPreservesColimits_generatedYoneda {𝒦 : ObjectProperty SSet.{u + 1}}
    (h𝒦 : ∀ K, 𝒦 K → FunctorToTypes.Small.{u} K) (a : (lift.{u, u + 1}.obj A) _⦋0⦌) :
    CorepresentedPreservesColimits 𝒦 ((generatedYoneda 𝒦 A).app (op ⦋0⦌) a) := by
  intro K hK q hq
  have := h𝒦 K hK
  have : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  have := quasicategory_generated (A := A) 𝒦
  have h := (isCompletelyCompact_iff_covariantYoneda _).1
    (isCompletelyCompact_printedYonedaVertex a.down) _
    ((isGeneratedCocompletion_generatedYoneda h𝒦).preserves hK q hq)
  have hv : (fullSubcategory (printedPresheaves A) (generatedPresheafObjects 𝒦 A)).ι.app (op ⦋0⦌)
      ((generatedYoneda 𝒦 A).app (op ⦋0⦌) a) = (printedYonedaEmbedding A).app (op ⦋0⦌) a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (generatedYoneda_ι 𝒦 A) (op ⦋0⦌)) a
  refine (isColimitDiagram_compactTestCone_comp_iff
    (isFullyFaithful_fullSubcategory_ι (generatedPresheafObjects 𝒦 A)) _ q).1 ?_
  rw [hv]
  exact (congrArg IsColimitDiagram (Category.assoc _ _ _)).mp h

theorem isFreeCocompletion_of_isGeneratedUnderColimits {A P : SSet.{u}} [A.Quasicategory]
    [P.Quasicategory] {𝒦 : ObjectProperty SSet.{u}} (hP : AdmitsColimitsIndexedBy 𝒦 P)
    {j : A ⟶ P} (hj : SimplicialMap.IsFullyFaithful j)
    (hjP : ∀ a, CorepresentedPreservesColimits (universeLiftShapes.{u, u + 1} 𝒦)
      (C := lift.{u, u + 1}.obj P) (ULift.up (j.app (op ⦋0⦌) a)))
    (hgen : ∀ x : P _⦋0⦌, ∃ K, 𝒦 K ∧ ∃ c : simplicialRightCone K ⟶ P, IsColimitDiagram c ∧
      (∀ k, ∃ a, Nonempty (SSet.HomotopyCategory.mk
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) ≅
          SSet.HomotopyCategory.mk (j.app (op ⦋0⦌) a))) ∧
      Nonempty (SSet.HomotopyCategory.mk (colimitConeApex c) ≅ SSet.HomotopyCategory.mk x)) : IsFreeCocompletion 𝒦 ∅ j := by
  let 𝒦' := universeLiftShapes.{u, u + 1} 𝒦
  have : (lift.{u, u + 1}.obj A).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance
  have : (lift.{u, u + 1}.obj P).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff P).2 inferInstance
  have : (generated 𝒦' A).Quasicategory := quasicategory_generated _
  refine .of_universeLift (fun _ h ↦ (Set.notMem_empty _ h).elim) ?_
  have h𝒦 : ∀ K, 𝒦' K → FunctorToTypes.Small.{u} K := by
    rintro K' ⟨K, hK, ⟨e⟩⟩ d
    exact small_of_injective (f := fun x : K'.obj d ↦ (e.hom.app d x).down)
      (ULift.down_injective.comp (e.app d).toEquiv.injective)
  have hy := isFreeCocompletion_generatedYoneda (A := A) h𝒦
  have hP' : AdmitsColimitsIndexedBy 𝒦' (lift.{u, u + 1}.obj P) := hP.universeLift
  have hj' : SimplicialMap.IsFullyFaithful (lift.{u, u + 1}.map j) :=
    LargeUniverseToposSheaves.isFullyFaithful_uliftFunctor_map hj
  obtain ⟨F, hF, hjF⟩ := hy.exists_extension (𝒦 := 𝒦') hP' (g := lift.{u, u + 1}.map j) fun _ _ h ↦
    (Set.notMem_empty _ h).elim
  have hFf : SimplicialMap.IsFullyFaithful F := by
    refine isFullyFaithful_of_isGeneratedUnderColimits
      (isGeneratedCocompletion_generatedYoneda h𝒦).generated hF
      (isFullyFaithful_generatedYoneda _) (isFullyFaithful_of_areHomotopic hjF.symm hj')
      (corepresentedPreservesColimits_generatedYoneda h𝒦) fun a ↦ ?_
    obtain ⟨i⟩ := hjF.nonempty_iso_app a
    exact (hjP a.down).of_retract (Retract.ofIso i)
  have hFe : SSet.categoricalEquivalences F := by
    refine (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).2 ⟨⟨fun y ↦ ?_⟩,
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        F).1 hFf⟩
    obtain ⟨K, hK, c, hc, hk, ⟨i⟩⟩ := hgen (SSet.HomotopyCategory.objEquiv y).down
    have hK' : 𝒦' (lift.{u, u + 1}.obj K) := ⟨K, hK, ⟨Iso.refl _⟩⟩
    have hyi := hFf.mem_essImage_of_isColimitDiagram (hy.admits hK') (hF hK') (liftCone.{u, u + 1} c)
      ((isColimitDiagram_liftCone_iff c).2 hc) fun k ↦ by
        obtain ⟨a, ⟨e⟩⟩ := hk k.down
        obtain ⟨e'⟩ := hjF.nonempty_iso_app (ULift.up a)
        have hv : (simplicialJoinInl (lift.{u, u + 1}.obj K) Δ[0] ≫ liftCone.{u, u + 1} c).app
            (op ⦋0⦌) k = ULift.up ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k.down) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (liftCone_diagram c) (op ⦋0⦌)) k
        rw [hv]
        exact ⟨SSet.HomotopyCategory.mk ((generatedYoneda 𝒦' A).app (op ⦋0⦌) (ULift.up a)),
          ⟨e' ≪≫ ((uliftHomotopyFunctor P).mapIso e).symm⟩⟩
    have hv : SSet.yonedaEquiv (simplicialJoinInr (lift.{u, u + 1}.obj K) Δ[0] ≫
        liftCone.{u, u + 1} c) = ULift.up (colimitConeApex c) :=
      congrArg SSet.yonedaEquiv (liftCone_point c)
    rw [hv] at hyi
    exact (SSet.mapHomotopyCategory F).essImage.prop_of_iso ((uliftHomotopyFunctor P).mapIso i) hyi
  have := (hy.comp_categoricalEquivalences hFe).of_areHomotopic hjF
  have hR : universeLiftDiagrams.{u, u + 1} (∅ : DiagramCollection A) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ ↦ Set.notMem_empty _ h
  exact hR ▸ this

end HigherAlgebra.Limits
