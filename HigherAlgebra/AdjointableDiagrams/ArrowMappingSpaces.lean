module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import LeanFormalizations.Quasicategories.CoherentMappingSpaceTransport
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Limits.EquivalencesOnMaps
import HigherAlgebra.Limits.ColimitCones
import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PresheafProductTopoi

/-!
# Mapping spaces of arrows
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Limits (terminal terminalIsTerminal)
open HigherToposTheory hiding rightMappingSpaceMap rightMappingSpace
open CartesianMonoidalCategory (lift lift_snd)
open HigherToposTheory.PointwiseKanExtension HigherToposTheory.CompactGlobalSectionsMate
open HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpaceMap IsInitial)
open scoped Simplicial Prod

universe u

namespace HigherAlgebra.AdjointableDiagrams

variable {X : SSet.{u}} [X.Quasicategory]

private def last : ObjectProperty (Δ[1] : SSet.{u}).HomotopyCategory := fun x ↦
  SSet.HomotopyCategory.objEquiv x = SSet.stdSimplex.obj₀Equiv.symm 1

private noncomputable def lastInclusion :
    (Δ[0] : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory _ last : SSet.{u}) :=
  SSet.Subcomplex.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
    (range_le_fullSubcategory_of_vertices _ _ fun _ ↦ rfl)

private instance : IsIso lastInclusion.{u} := by
  refine ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
  rw [← cancel_mono (HigherToposTheory.fullSubcategory _ _).ι]
  ext n x
  refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
  have h := (mem_fullSubcategory_obj _ _).1 x.2 (SimplexCategory.const ⦋0⦌ n.unop j)
  exact (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ SSet.stdSimplex.obj₀Equiv z) h).symm

private theorem isEmpty_commaLink :
    IsEmpty ((commaLink last.{u} (SSet.stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌) := by
  refine ⟨fun k ↦ ?_⟩
  let i := (HigherToposTheory.fullSubcategory _ last.{u}).ι
  let σ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0)
  let k' : (Δ[0] : SSet.{u}) ⟶ commaLink last.{u} (SSet.stdSimplex.obj₀Equiv.symm 0) :=
    SSet.yonedaEquiv.symm k
  let E : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
    simplicialJoinBifunctor.map (k' ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ linkEvaluation i σ
  have h₀ : simplicialJoinInr _ _ ≫ E = σ := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr]
  have h₁ : simplicialJoinInl _ _ ≫ E = k' ≫ linkProjection i σ ≫ i := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl]
  let e := (simplicialJoinStdIso.{u} 0 0).inv ≫ E
  have e₁ : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ e =
      k' ≫ linkProjection i σ ≫ i := by
    rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc, h₁]
  have e₀ : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ e = σ := by
    rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc, h₀]
  let y := (linkProjection i σ).app (op ⦋0⦌) k
  have hy : y.1 = SSet.stdSimplex.obj₀Equiv.symm 1 := (mem_fullSubcategory_obj_zero _ y.1).1 y.2
  let z : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv e
  have hle := (SSet.stdSimplex.asOrderHom z).monotone (Fin.zero_le 1)
  have z₁ : SSet.stdSimplex.asOrderHom z 0 = 1 := by
    have h := congrArg (fun w ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv w)) e₁
    have h' : SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (k' ≫ linkProjection i σ ≫ i)) =
        SSet.stdSimplex.obj₀Equiv y.1 := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [h', hy, Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality] at h
    exact h
  have z₀ : SSet.stdSimplex.asOrderHom z 1 = 0 := by
    have h := congrArg (fun w ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv w)) e₀
    dsimp only [σ] at h
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality] at h
    exact h
  rw [z₁, z₀] at hle
  exact absurd hle (by decide)

private theorem isPointwiseLeftKan {F : (Δ[1] : SSet.{u}) ⟶ X}
    (hF : IsInitial X (F.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))) :
    FullInclusionKanExtension.IsPointwiseLeftKan last F := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (SSet.quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from X) :=
    (SSet.quasicategory_iff_innerFibration X).1 inferInstance
  intro x
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases t
  · refine (isColimitDiagram_iff_isInitial_of_isInitial
      (nonempty_isInitial_iff_isEmpty.2 isEmpty_commaLink).some _).2 ?_
    change IsInitial X (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ linkEvaluation _ _ ≫ F))
    rw [linkEvaluation_inr_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hF
  · have h := isRelativeColimitDiagram_inducedCommaCone_of_included (P := last)
      (p := terminal.from X) (F := F) (SSet.stdSimplex.obj₀Equiv.symm 1)
      (SSet.stdSimplex.obj₀Equiv.injective rfl)
    rwa [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff] at h

private theorem equivalence_eval_point (F G : ((ihom (Δ[0] : SSet.{u})).obj X) _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (rightMappingSpaceMap (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) X) F G) := by
  have := PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext (C := X)
    (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)
    fun f g ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext f g
  exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _

/-- Let `F` be an arrow with initial source. Evaluation at the target is an equivalence on the maps
from `F` to every arrow. -/
theorem hasSimplicialHomotopyInverse_evalAtVertex_one {F : (Δ[1] : SSet.{u}) ⟶ X}
    (hF : IsInitial X (F.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (G : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) X)
        (SSet.functionSpaceVertexEquiv _ X F) G) := by
  obtain ⟨G, rfl⟩ := (SSet.functionSpaceVertexEquiv _ X).surjective G
  have (K : SSet.{u}) := quasicategory_ihom K X
  have hE : (pre (HigherToposTheory.fullSubcategory _ last.{u}).ι).app X ≫
      (pre lastInclusion).app X ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) X =
        evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) X := by
    rw [pre_app_comp_evalAtVertex, pre_app_comp_evalAtVertex]
    rfl
  have h (K L : SSet.{u}) (f : K ⟶ L) [IsIso f] : IsIso ((pre f).app X) :=
    inferInstanceAs (IsIso ((internalHom.map f.op).app X))
  rw [← hE]
  refine hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp ?_
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp
      (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _)
      (equivalence_eval_point _ _))
  exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_geometric
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_rightMappingSpace_pre_of_isPointwiseLeftKan last F G
        (isPointwiseLeftKan hF)))

/-- Evaluation at the source is an equivalence on the maps from a constant arrow to every arrow. -/
theorem hasSimplicialHomotopyInverse_evalAtVertex_zero (x : X _⦋0⦌)
    (G : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) X)
        (SSet.functionSpaceVertexEquiv _ X (SSet.const x)) G) := by
  have (K : SSet.{u}) := quasicategory_ihom K X
  have hE : (pre (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom)).app X ≫
      evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) X =
        evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) X := by
    rw [pre_app_comp_evalAtVertex]
    refine congrArg (evalAtVertex · X) ?_
    rw [simplicialJoinStdIso_inl]
    rfl
  rw [← hE]
  refine hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp
    (Limits.hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isColimitDiagram
      (simplicialJoinStdIso 0 0).hom ?_ G) (equivalence_eval_point _ _)
  rw [Equiv.symm_apply_apply]
  exact isColimitDiagram_pointCone_of_isEquivalenceEdge (isEquivalenceEdge_const x)

end HigherAlgebra.AdjointableDiagrams
