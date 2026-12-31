module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.FiniteSpaces.Defs
public import HigherAlgebra.Presentable.StableEnvelope
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherAlgebra.Excision.FiniteLimitPreservation
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.FiniteSpaces.ZeroSphereArrow
import HigherAlgebra.Presentable.ArrowTarget
import HigherAlgebra.Presentable.FiberwiseSpectraEnvelope
import HigherAlgebra.Presentable.StableEnvelopeInvariance
import HigherAlgebra.SimplicialSet.MonoEdge
import HigherAlgebra.Spectra.ArrowTargetSpectra
import HigherAlgebra.Spectra.Evaluation.ZeroSpherePushout
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# Excisive functors as a tangent bundle

Let `C` be a presentable ∞-category and let `α : S⁰ ⟶ *` be an arrow from the zero-sphere to a
final object in the pointed finite spaces. We show that the functor from the excisive functors
`S_*^fin ⟶ C` to the arrows of `C`, which carries `X` to `X(S⁰) ⟶ X(*)`, is a stable envelope of
the target evaluation `Fun(Δ¹, C) ⟶ C`, that is, a tangent bundle of `C`.

The excisive functors are equivalent to the spectrum objects in the fibers of the target
evaluation: the functor `X` corresponds to the diagram of the arrows `X(K) ⟶ X(*)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Quasicategory
open HigherAlgebra.Spectra
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open LeanFormalizations.Quasicategories (IsFinal IsInitial arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable

/-- An arrow from the zero-sphere to a final pointed finite space is a monomorphism. -/
private theorem mono_of_isPushoutSquare
    {α : (Δ[1] : SSet.{u + 1}) ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1})}
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (finiteSpaces.{u} : SSet.{u + 1})}
    (hσ : IsPushoutSquare σ)
    (h00 : IsInitial _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
    (h10 : IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h01 : IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)))
    (hs : (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) (finiteSpaces.{u} : SSet.{u + 1})).symm
      (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1 = squareRightEdge σ)
    (hz : IsFinal _ (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) : Mono α := by
  have : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  refine SimplicialSet.mono_of_app_ne α fun h ↦ not_isFinal_of_isPushoutSquare hσ h00 h10 h01 ?_
  rw [← h] at hz
  have hz := (isFinal_pointedObjects_iff (C := (finiteSpaces.{u} : SSet.{u + 1})) _).1 hz
  have key : (pointedObjectsTarget _).app (op ⦋0⦌)
      (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
    change (arrowEndpoint _ 1).app (op ⦋0⦌) (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1 = _
    rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ _)
      (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1, hs, arrowEndpoint_eq_evalAtVertex,
      evalAtVertex_functionSpaceVertexEquiv]
    rfl
  exact key ▸ hz

/-- A map to the functor category has values in the excisive functors if and only if its vertices
are excisive. -/
private theorem range_le_excisiveFunctors_iff {K C A : SSet.{u}} (f : A ⟶ (ihom K).obj C) :
    Subcomplex.range f ≤ excisiveFunctors K C ↔
      ∀ a : A _⦋0⦌, IsExcisive (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const a) ≫
        uncurry f) := by
  have h (a : A _⦋0⦌) := LocalEquivalences.functionSpaceVertexEquiv_symm_app f a
  simp only [← h]
  exact ⟨fun hf a ↦ (mem_fullSubcategory_obj_zero _ _).1 (hf _ ⟨a, rfl⟩),
    fun hf ↦ range_le_fullSubcategory_of_vertices _ _ hf⟩

/-- Restriction of the excisive functors along a monomorphism is a categorical fibration. -/
private theorem isCategoricalFibration_excisiveFunctors_pre {K L C : SSet.{u}} [C.Quasicategory]
    (α : L ⟶ K) [Mono α] :
    IsCategoricalFibration ((excisiveFunctors K C).ι ≫ (pre α).app C) := by
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have : ((ihom L).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := ((ihom K).obj C).HomotopyCategory)
      fun X ↦ IsExcisive ((functionSpaceVertexEquiv K C).symm (HomotopyCategory.objEquiv X)) := by
    refine ⟨fun {X Y} e h ↦ h.of_areHomotopic ⟨?_⟩⟩
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact e
  have h : categoricalFibrations ((excisiveFunctors K C).ι ≫ (pre α).app C) :=
    categoricalFibrations.comp_mem _ _ (categoricalFibrations_fullSubcategory_ι _)
      (categoricalFibrations_of_quasicategoryIsofibrations
        (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono α C))
  intro A B i _ hi
  exact SimplicialMap.IsCategoricalFibration.of_categoricalFibrations h i hi

/-- **The excisive functors form a tangent bundle.** Let `C` be a presentable ∞-category and let
`α` be an arrow from the zero-sphere to a final object in the pointed finite spaces. Then the
restriction of the excisive functors along `α` is a stable envelope of the target evaluation. -/
theorem isStableEnvelopeOfFibration_excisiveFunctors {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {α : (Δ[1] : SSet.{u + 1}) ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1})}
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (finiteSpaces.{u} : SSet.{u + 1})}
    (hσ : IsPushoutSquare σ)
    (h00 : IsInitial _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
    (h10 : IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h01 : IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)))
    (hs : (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) (finiteSpaces.{u} : SSet.{u + 1})).symm
      (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1 = squareRightEdge σ)
    (hz : IsFinal _ (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsStableEnvelopeOfFibration (arrowEndpoint C 1)
      ((excisiveFunctors (pointedFiniteSpaces.{u} : SSet.{u + 1}) C).ι ≫ (pre α).app C) := by
  have := mono_of_isPushoutSquare hσ h00 h10 h01 hs hz
  have : (pointedFiniteSpaces.{u} : SSet.{u + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ C
  have : ((ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ C
  have : (excisiveFunctors (pointedFiniteSpaces.{u} : SSet.{u + 1}) C :
      SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hp := isPresentableFibration_arrowEndpoint_one hC
  obtain ⟨Φ, hΦ, h⟩ := fiberwiseSubdiagrams.exists_categoricalEquivalences_of_isFinal hz
    hp.isCartesian (fiberwiseSpectra.isClosedUnderCartesianSources hp)
    (isSourceProperty_isFiberSpectrum hp.isCartesian hz) α rfl
    (excisiveFunctors (pointedFiniteSpaces.{u} : SSet.{u + 1}) C) range_le_excisiveFunctors_iff
  have he : IsCategoricalFibration ((excisiveFunctors _ C).ι ≫ (pre α).app C) :=
    isCategoricalFibration_excisiveFunctors_pre α
  rw [← h] at he ⊢
  exact IsStableEnvelopeOfFibration.comp_of_categoricalEquivalences hp.isCartesian
    (isStableEnvelopeOfFibration_eval hp ⟨_, isZeroSphere_of_isPushoutSquare σ h00 h10 h01 hσ
      hs.symm⟩) hΦ he

end HigherAlgebra.Presentable
