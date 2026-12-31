module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter7.PointedObjects
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Cofiber
import HigherAlgebra.Excision.RightExact
import HigherAlgebra.Fibrations.CylinderLifting
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Limits.ArrowKanExtension
import HigherAlgebra.Limits.ColimitCones
import HigherAlgebra.Limits.KanExtensionHomotopies
import HigherAlgebra.Limits.PushoutCoproduct
import HigherAlgebra.Limits.Rectangles
import HigherAlgebra.Limits.SpanExtensions
import HigherAlgebra.Pointed.CofiberAdjunction
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.PointedObjects.Colimits
import HigherAlgebra.PointedObjects.Free
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Quasicategories.TransformationComponents
import HigherAlgebra.Spectra.FiniteSpacesUniversal
import HigherAlgebra.Spectra.FreePointing
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.PointedObjectsFibration
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PresheafProductTopoi
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Evaluation of spectra in a stable quasicategory

Higher Algebra, Lemma 1.4.2.19 and Proposition 1.4.2.21 (pp. 146–147).

For a quasicategory `C` admitting finite colimits and a final object, and a stable quasicategory
`D`, restriction along a left adjoint `f : C ⟶ C∗` to forgetting the basepoint defines a
categorical equivalence from reduced excisive functors `Exc∗(C∗, D)` to right exact functors
`Fun^{rex}(C, D)` (`isCategoricalEquivalence_excisionAlongFreePointing`). The inverse evaluates a
right exact functor on each pointed arrow of `C` and takes its cofiber (`cofiberReduction`).

Combining this equivalence with the universal property of finite spaces (Remark 1.4.2.6,
`isCategoricalEquivalence_evalAtVertex_rightExact_finiteSpaces`) yields Proposition 1.4.2.21:
for every stable quasicategory `D`, evaluation at a pointed zero-sphere
`Ω∞ : Sp(D) ⟶ D` is a categorical equivalence (`isCategoricalEquivalence_omegaInfinity_of_isStable`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Limits
open HigherAlgebra.Pointed HigherAlgebra.PointedObjects HigherAlgebra.Quasicategories
open HigherAlgebra.Stable
open HigherToposTheory.CoefficientSheafIntersection (functorSwapIso functorSwapIso_hom_evalAtVertex)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge isPushoutSquare_braiding_iff)
open LeanFormalizations.Quasicategories (IsPointed IsZero IsInitial IsFinal
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

private theorem areHomotopic_pre_cofiberOnPointedObjects
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hfin : AdmitsFiniteColimits C) (hC_final : ∃ t, IsFinal C t) (hD : IsStable D)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (η_f : AdjunctionUnitTransformation f (pointedObjectsTarget C)) (hη_f : η_f.IsUnit)
    (s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u}))
    (hs : s ≫ topEdge D = 𝟙 _)
    (G : D ⟶ (ihom (Δ[1] : SSet.{u})).obj D)
    (hG : G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = 𝟙 D)
    (hG₀ : ∀ x : D _⦋0⦌, IsPointwiseLeftKan targetVertex
      ((functionSpaceVertexEquiv _ D).symm (G.app (op ⦋0⦌) x)))
    (η_cof : AdjunctionUnitTransformation (cofiberFunctor s) G)
    (hη_cof : IsCofiberUnit s η_cof) (hη_cof_unit : η_cof.IsUnit) :
    let E := reducedExcisiveFunctors (pointedObjects C) D
    AreHomotopic (E.ι ≫ (pre f).app D ≫ cofiberOnPointedObjects C s) E.ι := by
  intro E
  let P : SSet.{u} := (pointedObjects C : SSet.{u})
  have : P.Quasicategory := inferInstance
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  have : ((ihom P).obj D).Quasicategory := functorSimplicialSet_quasicategory P D
  have : (E : SSet.{u}).Quasicategory := quasicategory_reducedExcisiveFunctors P D
  have huncurry_cof {K : SSet.{u}} (H : K ⟶ (ihom C).obj D) :
      uncurry (H ≫ cofiberOnPointedObjects C s) =
        curry ((α_ (Δ[1] : SSet.{u}) P K).inv ≫ (uncurry (pointedObjects C).ι ▷ K) ≫ uncurry H) ≫
          cofiberFunctor s := by
    dsimp only [cofiberOnPointedObjects]
    rw [← Category.assoc, uncurry_natural_right]
    congr 1
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, uncurry_curry]
    rfl
  rw [← curry_uncurry (E.ι ≫ (pre f).app D ≫ cofiberOnPointedObjects C s),
    ← curry_uncurry E.ι, areHomotopic_curry_iff]
  · obtain ⟨i_P, Hγ, hi_P, hi_P₀, hσ_P_po_all⟩ :=
      exists_freePointing_counit_homotopy hfin hC_final η_f hη_f
    -- Whisker `Hγ` with `E.ι` on `(Δ[1] ⊗ P) ⊗ E` (i.e. `Δ[1] ⊗ (P ⊗ E)`), and compare `i_P ▷ E` with `uncurry E.ι ≫ G`!
    let aE : P ⊗ (E : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D :=
      curry ((α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫
        (uncurry (pointedObjects C).ι ▷ (E : SSet.{u})) ≫ uncurry (E.ι ≫ (pre f).app D))
    let iE : P ⊗ (E : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D :=
      curry ((α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫
        (uncurry i_P ▷ (E : SSet.{u})) ≫ uncurry E.ι)
    let bE : P ⊗ (E : SSet.{u}) ⟶ D := uncurry E.ι
    have haE_eq : uncurry aE =
        (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ ((uncurry (pointedObjects C).ι ≫ f) ▷ (E : SSet.{u})) ≫ uncurry E.ι := by
      dsimp only [aE]
      rw [uncurry_curry, uncurry_pre_app, ← Category.assoc (uncurry (pointedObjects C).ι ▷ (E : SSet.{u})),
        ← comp_whiskerRight]
    -- Compare `iE` and `bE ≫ G`: both land in `arrowsFromZero D` over `bE`.
    have hiE_mem : Subcomplex.range iE ≤ arrowsFromZero D := by
      refine range_le_fullSubcategory_of_vertices _ _ fun v => ?_
      let p : P _⦋0⦌ := (fst P (E : SSet.{u})).app (op ⦋0⦌) v
      let Fv : (E : SSet.{u}) _⦋0⦌ := (snd P (E : SSet.{u})).app (op ⦋0⦌) v
      refine (isPointwiseLeftKan_targetVertex_iff_isZero hD.1 _).mpr ?_
      have h0 : ((functionSpaceVertexEquiv _ D).symm (iE.app (op ⦋0⦌) v)).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) =
          ((functionSpaceVertexEquiv P D).symm Fv.val).app (op ⦋0⦌)
            ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) P).app (op ⦋0⦌) p) := by
        have hcomp : lift (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
            (SSet.const (X := (Δ[0] : SSet.{u})) v) ≫
            (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ (uncurry i_P ▷ (E : SSet.{u})) ≫ uncurry E.ι =
            SSet.const (((functionSpaceVertexEquiv P D).symm Fv.val).app (op ⦋0⦌)
              ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) P).app (op ⦋0⦌) p)) := by
          have h1 : lift (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
              (SSet.const (X := (Δ[0] : SSet.{u})) v) ≫
              (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ (uncurry i_P ▷ (E : SSet.{u})) =
              lift (SSet.const (X := (Δ[0] : SSet.{u})) ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) P).app (op ⦋0⦌) p))
                (SSet.const (X := (Δ[0] : SSet.{u})) Fv) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
                CartesianMonoidalCategory.lift_fst]
              have hl : lift (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
                  (SSet.const (X := (Δ[0] : SSet.{u})) v) ≫
                  (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ fst _ _ =
                  SSet.const p ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 P) := by
                apply CartesianMonoidalCategory.hom_ext
                · simp [SSet.comp_const]
                · simp only [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_snd]
                  rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.const_comp]; rfl
              rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), hl,
                Category.assoc, ← comp_evalAtVertex, SSet.const_comp]
            · dsimp only [P]
              simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
                CartesianMonoidalCategory.associator_inv_snd]
              rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.const_comp]; rfl
          rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), h1]
          have h2 : lift (SSet.const (X := (Δ[0] : SSet.{u})) ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) P).app (op ⦋0⦌) p))
              (SSet.const (X := (Δ[0] : SSet.{u})) Fv) ≫ uncurry E.ι =
              SSet.const (X := (Δ[0] : SSet.{u})) ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) P).app (op ⦋0⦌) p) ≫
                (functionSpaceVertexEquiv P D).symm Fv.val := by
            have h3 : lift (SSet.const (X := (Δ[0] : SSet.{u})) ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) P).app (op ⦋0⦌) p))
                (SSet.const (X := (Δ[0] : SSet.{u})) Fv) =
                SSet.const (X := (Δ[0] : SSet.{u})) ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) P).app (op ⦋0⦌) p) ≫
                  lift (𝟙 P) (SSet.const (X := P) Fv) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
            rw [h3, Category.assoc]
            have h4 : uncurry E.ι = (P ◁ E.ι) ≫ uncurry (𝟙 ((ihom P).obj D)) := by
              rw [← uncurry_natural_left, Category.comp_id]
            have hsymm : (functionSpaceVertexEquiv P D).symm Fv.val =
                lift (𝟙 P) (SSet.const (X := P) Fv.val) ≫ uncurry (𝟙 ((ihom P).obj D)) :=
              LocalEquivalences.functionSpaceVertexEquiv_symm_app (𝟙 ((ihom P).obj D)) Fv.val
            rw [h4, hsymm, ← Category.assoc, ← Category.assoc,
              ← Category.assoc (SSet.const (X := (Δ[0] : SSet.{u})) _)]
            refine congrArg (· ≫ uncurry (𝟙 ((ihom P).obj D))) ?_
            rw [Category.assoc]
            refine congrArg (_ ≫ ·) ?_
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
          rw [h2, SSet.const_comp]
        have hcomp' := congrArg SSet.yonedaEquiv hcomp
        rw [SSet.yonedaEquiv_const] at hcomp'
        have hlhs : ((functionSpaceVertexEquiv _ D).symm (iE.app (op ⦋0⦌) v)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) =
            SSet.yonedaEquiv (lift (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
              (SSet.const (X := (Δ[0] : SSet.{u})) v) ≫
              (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ (uncurry i_P ▷ (E : SSet.{u})) ≫ uncurry E.ι) := by
          have h0_eq : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D).symm (iE.app (op ⦋0⦌) v) =
              lift (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
                (SSet.const (X := (Δ[0] : SSet.{u})) v) ≫
                (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ (uncurry i_P ▷ (E : SSet.{u})) ≫ uncurry E.ι := by
            rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app]
            dsimp only [iE]
            rw [uncurry_curry, ← Category.assoc]
            refine congrArg (· ≫ _) ?_
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          have hy := congrArg SSet.yonedaEquiv h0_eq
          rw [SSet.const_comp, SSet.yonedaEquiv_const] at hy
          exact hy
        exact hlhs.trans hcomp'
      change IsZero D (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D).symm
        (iE.app (op ⦋0⦌) v)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      rw [h0]
      obtain ⟨zD, hzD⟩ := hD.1
      have hFred : IsReduced ((functionSpaceVertexEquiv P D).symm Fv.val) :=
        (mem_fullSubcategory_obj_zero _ _).mp Fv.property.2
      exact isZero_of_isFinal hzD (hFred _ (hi_P₀ p).2)
    have hiE_ev1 : iE ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = bE := by
      rw [comp_evalAtVertex]
      dsimp only [iE, bE]
      rw [uncurry_curry]
      have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫
          (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ (uncurry i_P ▷ (E : SSet.{u})) =
          (i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) P) ▷ (E : SSet.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
          have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫
              (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ fst _ _ =
              fst P (E : SSet.{u}) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 P) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          calc lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (P ⊗ (E : SSet.{u}))) ≫
                (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ fst ((Δ[1] : SSet.{u}) ⊗ P) (E : SSet.{u}) ≫ uncurry i_P
              = (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (P ⊗ (E : SSet.{u}))) ≫
                  (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ fst ((Δ[1] : SSet.{u}) ⊗ P) (E : SSet.{u})) ≫ uncurry i_P := by
                  simp only [Category.assoc]
            _ = fst P (E : SSet.{u}) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 P) ≫ uncurry i_P := by
                  rw [h2, Category.assoc]
            _ = fst P (E : SSet.{u}) ≫ i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) P := by
                  rw [← comp_evalAtVertex]
        · dsimp only [P]
          rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.associator_inv_snd, ← Category.assoc,
            CartesianMonoidalCategory.lift_snd, Category.id_comp]
          exact (CartesianMonoidalCategory.whiskerRight_snd _ _).symm
      have h1' : (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (P ⊗ (E : SSet.{u}))) ≫
          (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv) ≫ (uncurry i_P ▷ (E : SSet.{u})) =
          (i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) P) ▷ (E : SSet.{u}) := by
        simpa only [Category.assoc] using h1
      rw [← Category.assoc, ← Category.assoc, h1', hi_P, id_whiskerRight, Category.id_comp]
    have hG_mem : Subcomplex.range G ≤ arrowsFromZero D :=
      range_le_fullSubcategory_of_vertices _ _ hG₀
    let iE_sub : P ⊗ (E : SSet.{u}) ⟶ (arrowsFromZero D : SSet.{u}) := Subcomplex.lift iE hiE_mem
    let bG_sub : P ⊗ (E : SSet.{u}) ⟶ (arrowsFromZero D : SSet.{u}) := bE ≫ Subcomplex.lift G hG_mem
    have heq_sub : iE_sub ≫ (arrowsFromZero D).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D =
        bG_sub ≫ (arrowsFromZero D).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D := by
      dsimp only [iE_sub, bG_sub]
      rw [Subcomplex.lift_ι_assoc, hiE_ev1, Category.assoc, Subcomplex.lift_ι_assoc, hG, Category.comp_id]
    obtain ⟨k_cyl, hk₀, hk₁, hk_ev1⟩ := Fibrations.exists_cylinder_lift_of_trivialKanFibrations
      (trivialKanFibrations_arrowsFromZero hD.1) heq_sub
    let H_iG : SSet.Homotopy iE (bE ≫ G) :=
      { h := k_cyl ≫ (arrowsFromZero D).ι
        h₀ := by change SSet.ι₀ ≫ _ = iE; rw [← Category.assoc, hk₀, Subcomplex.lift_ι]
        h₁ := by change SSet.ι₁ ≫ _ = bE ≫ G; rw [← Category.assoc, hk₁, Category.assoc, Subcomplex.lift_ι]
        rel := ((Subcomplex.isInitialBot (X := P ⊗ (E : SSet.{u}))).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
    have hH_iG_iso : IsIso (natTransHom H_iG) :=
      isIso_natTransHom_of_arrowsFromZero_lift hD.1
        (Subcomplex.lift_ι iE hiE_mem)
        (by dsimp only [bG_sub]; rw [Category.assoc, Subcomplex.lift_ι])
        hiE_ev1 (by rw [Category.assoc, hG, Category.comp_id])
        hk₀ hk₁ hk_ev1 H_iG rfl
    -- Build `Hγ_E : aE ⟶ iE` and `uE : aE ⟶ bE ≫ G`!
    let Hγ_E : SSet.Homotopy aE iE :=
      { h := curry ((α_ (Δ[1] : SSet.{u}) (P ⊗ (E : SSet.{u})) (Δ[1] : SSet.{u})).inv ≫
          ((α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ▷ Δ[1]) ≫
          (α_ ((Δ[1] : SSet.{u}) ⊗ P) (E : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
          (((Δ[1] : SSet.{u}) ⊗ P) ◁ (β_ (E : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
          (α_ ((Δ[1] : SSet.{u}) ⊗ P) (Δ[1] : SSet.{u}) (E : SSet.{u})).inv ≫
          (Hγ.h ▷ (E : SSet.{u})) ≫ uncurry E.ι)
        h₀ := by
          change SSet.ι₀ ≫ _ = aE
          apply uncurry_injective
          rw [uncurry_natural_left, uncurry_curry, haE_eq]
          have h1 : ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫
              (α_ (Δ[1] : SSet.{u}) (P ⊗ (E : SSet.{u})) (Δ[1] : SSet.{u})).inv ≫
              ((α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ▷ Δ[1]) ≫
              (α_ ((Δ[1] : SSet.{u}) ⊗ P) (E : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
              (((Δ[1] : SSet.{u}) ⊗ P) ◁ (β_ (E : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
              (α_ ((Δ[1] : SSet.{u}) ⊗ P) (Δ[1] : SSet.{u}) (E : SSet.{u})).inv =
              (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ (SSet.ι₀ ▷ (E : SSet.{u})) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply CartesianMonoidalCategory.hom_ext
              · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
              · simp [SSet.ι₀]
            · simp [SSet.ι₀]
          simp only [← Category.assoc]
          have h1' : ((((((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫
              (α_ (Δ[1] : SSet.{u}) (P ⊗ (E : SSet.{u})) (Δ[1] : SSet.{u})).inv) ≫
              ((α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ▷ Δ[1])) ≫
              (α_ ((Δ[1] : SSet.{u}) ⊗ P) (E : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
              (((Δ[1] : SSet.{u}) ⊗ P) ◁ (β_ (E : SSet.{u}) (Δ[1] : SSet.{u})).hom)) ≫
              (α_ ((Δ[1] : SSet.{u}) ⊗ P) (Δ[1] : SSet.{u}) (E : SSet.{u})).inv =
              (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ (SSet.ι₀ ▷ (E : SSet.{u})) := by
            simpa only [Category.assoc] using h1
          rw [h1', Category.assoc _ (SSet.ι₀ ▷ _), ← comp_whiskerRight,
            show SSet.ι₀ ≫ Hγ.h = uncurry (pointedObjects C).ι ≫ f from Hγ.h₀]
        h₁ := by
          change SSet.ι₁ ≫ _ = iE
          apply uncurry_injective
          rw [uncurry_natural_left, uncurry_curry]
          dsimp only [iE]
          rw [uncurry_curry]
          have h1 : ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫
              (α_ (Δ[1] : SSet.{u}) (P ⊗ (E : SSet.{u})) (Δ[1] : SSet.{u})).inv ≫
              ((α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ▷ Δ[1]) ≫
              (α_ ((Δ[1] : SSet.{u}) ⊗ P) (E : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
              (((Δ[1] : SSet.{u}) ⊗ P) ◁ (β_ (E : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
              (α_ ((Δ[1] : SSet.{u}) ⊗ P) (Δ[1] : SSet.{u}) (E : SSet.{u})).inv =
              (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ (SSet.ι₁ ▷ (E : SSet.{u})) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply CartesianMonoidalCategory.hom_ext
              · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
              · simp [SSet.ι₁]
            · simp [SSet.ι₁]
          simp only [← Category.assoc]
          have h1' : ((((((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫
              (α_ (Δ[1] : SSet.{u}) (P ⊗ (E : SSet.{u})) (Δ[1] : SSet.{u})).inv) ≫
              ((α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ▷ Δ[1])) ≫
              (α_ ((Δ[1] : SSet.{u}) ⊗ P) (E : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
              (((Δ[1] : SSet.{u}) ⊗ P) ◁ (β_ (E : SSet.{u}) (Δ[1] : SSet.{u})).hom)) ≫
              (α_ ((Δ[1] : SSet.{u}) ⊗ P) (Δ[1] : SSet.{u}) (E : SSet.{u})).inv =
              (α_ (Δ[1] : SSet.{u}) P (E : SSet.{u})).inv ≫ (SSet.ι₁ ▷ (E : SSet.{u})) := by
            simpa only [Category.assoc] using h1
          rw [h1', Category.assoc _ (SSet.ι₁ ▷ _), ← comp_whiskerRight,
            show SSet.ι₁ ≫ Hγ.h = uncurry i_P from Hγ.h₁]
        rel := ((Subcomplex.isInitialBot (X := P ⊗ (E : SSet.{u}))).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
    let uE : functorHomotopyObj aE ⟶ functorHomotopyObj (bE ≫ G) :=
      natTransHom Hγ_E ≫ natTransHom H_iG
    let vE : functorHomotopyObj (aE ≫ cofiberFunctor s) ⟶ functorHomotopyObj bE :=
      natTransWhiskerRight (cofiberFunctor s) rfl (Category.assoc bE G (cofiberFunctor s)) uE ≫
        natTransWhiskerLeft bE rfl (Category.comp_id bE) hη_cof_unit.counit
    -- Show `IsIso vE` pointwise using `isIso_cofiber_transpose_of_isPushoutSquare`!
    have hvE_iso : IsIso vE := by
      rw [isIso_iff_isIso_natTransComponent]
      intro v
      let p : P _⦋0⦌ := (fst P (E : SSet.{u})).app (op ⦋0⦌) v
      let Fv : (E : SSet.{u}) _⦋0⦌ := (snd P (E : SSet.{u})).app (op ⦋0⦌) v
      let F : P ⟶ D := (functionSpaceVertexEquiv P D).symm Fv.val
      have hF_exc : IsExcisive F := (mem_fullSubcategory_obj_zero _ _).mp Fv.property.1
      have hF_po : PreservesPushouts F := (isExcisive_iff_preservesPushouts hD).mp hF_exc
      -- At `v`, `natTransComponent (natTransHom Hγ_E) v` is `((ihom Δ[1]).map F)` applied to `σ_P(p)`!
      let σ_P : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ P :=
        lift (lift (fst _ _) (SSet.const p)) (snd _ _) ≫ Hγ.h
      have hσ_P_po : IsPushoutSquare σ_P := hσ_P_po_all p
      have hFσ_po : IsPushoutSquare (σ_P ≫ F) := by
        unfold IsPushoutSquare at hσ_P_po ⊢
        simpa only [Category.assoc] using hF_po (horn20RightConeIsoSquare.hom ≫ σ_P) hσ_P_po
      -- Show `e_u : Edge (aE v) (G (bE v))` representing `natTransComponent uE v` is a pushout square!
      obtain ⟨eu₀, heu₀⟩ := exists_edge_of_homotopyCategory_hom (natTransComponent uE v)
      let eu : Edge (aE.app (op ⦋0⦌) v) ((bE ≫ G).app (op ⦋0⦌) v) :=
        Edge.mk eu₀.edge eu₀.src_eq eu₀.tgt_eq
      have heu : homMk eu = natTransComponent uE v := heu₀
      have heu_adj : homMk eu =
          natTransComponent (natTransHom η_cof) (aE.app (op ⦋0⦌) v) ≫
            (mapHomotopyCategory G).map (natTransComponent vE v) :=
        heu.trans (homotopyCategory_cofiber_transpose_eq hη_cof_unit uE v)
      have heu_po : IsPushoutSquare (uncurry (SSet.yonedaEquiv.symm eu.edge)) := by
        -- `natTransComponent uE v = natTransComponent (natTransHom Hγ_E) v ≫ iso_iG`
        -- where `Hγ_E` at `v` has square `σ_P ≫ F` (pushout!) and `iso_iG` is an iso in `(ihom Δ[1]).obj D`!
        have hHγE_sq : uncurry (SSet.yonedaEquiv.symm (SliceClassification.homEdge Hγ_E v).edge) =
            σ_P ≫ F := by
          rw [SliceClassification.homEdge_yoneda]
          dsimp only [Hγ_E, σ_P, F]
          rw [uncurry_natural_left, uncurry_curry]
          simp only [← Category.assoc]
          rw [uncurry_whiskerRight_Hγ_aux Hγ.h v p Fv rfl rfl]
          have h2 : lift (lift (lift (fst _ _) (SSet.const p)) (snd _ _) ≫ Hγ.h) (SSet.const Fv) =
              (lift (lift (fst _ _) (SSet.const p)) (snd _ _) ≫ Hγ.h) ≫ lift (𝟙 P) (SSet.const Fv) := by
            dsimp only [P]
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          rw [h2, Category.assoc]
          have h3 : lift (𝟙 P) (SSet.const Fv) ≫ uncurry E.ι =
              lift (𝟙 P) (SSet.const Fv.val) ≫ uncurry (𝟙 ((ihom P).obj D)) := by
            have h4 : uncurry E.ι = (P ◁ E.ι) ≫ uncurry (𝟙 ((ihom P).obj D)) := by
              rw [← uncurry_natural_left, Category.comp_id]
            rw [h4, ← Category.assoc]
            refine congrArg (· ≫ _) ?_
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
          rw [h3]
          exact congrArg ((lift (lift (fst _ _) (SSet.const p)) (snd _ _) ≫ Hγ.h) ≫ ·)
            (LocalEquivalences.functionSpaceVertexEquiv_symm_app (𝟙 ((ihom P).obj D)) Fv.val).symm
        -- Paste `σ_P ≫ F` with the isomorphism square `H_iG v`!
        let e_γE := SliceClassification.homEdge Hγ_E v
        let e_iG := SliceClassification.homEdge H_iG v
        let A_sq := uncurry (SSet.yonedaEquiv.symm e_γE.edge)
        let B_sq := uncurry (SSet.yonedaEquiv.symm e_iG.edge)
        have hB_eq : IsPushoutSquare B_sq := by
          have : IsIso (homMk e_iG) := by
            dsimp only [e_iG]
            rw [← natTransComponent_natTransHom]
            exact (isIso_iff_isIso_natTransComponent (natTransHom H_iG)).mp hH_iG_iso v
          have heq_v (i : Fin 2) : IsEquivalenceEdge
              (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ B_sq) := by
            have hside : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ B_sq =
                SSet.yonedaEquiv.symm (e_iG.map (evalAtVertex (stdSimplex.obj₀Equiv.symm i) D)).edge := by
              dsimp only [B_sq]
              rw [← comp_evalAtVertex, Edge.map_edge, SSet.yonedaEquiv_symm_comp]
            rw [hside]
            have hiso : IsIso (homMk (e_iG.map (evalAtVertex (stdSimplex.obj₀Equiv.symm i) D))) := by
              rw [← SSet.mapHomotopyCategory_map_homMk]
              exact Functor.map_isIso _ _
            have haux : ∀ {x y : D _⦋0⦌} (e' : Edge x y), IsIso (homMk e') →
                IsEquivalenceEdge (SSet.yonedaEquiv.symm e'.edge) := by
              rintro x y ⟨edge, rfl, rfl⟩ he'
              change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm edge))))
              rwa [Equiv.apply_symm_apply]
            exact haux _ hiso
          exact isPushoutSquare_of_isEquivalenceEdge_vertical B_sq (heq_v 0) (heq_v 1)
        have hmatch_u : squareRightEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ A_sq) =
            squareLeftEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B_sq) := by
          dsimp only [A_sq, B_sq, squareRightEdge, squareLeftEdge]
          rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom,
            ← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom,
            ← LocalEquivalences.functionSpaceVertexEquiv_symm_app,
            ← LocalEquivalences.functionSpaceVertexEquiv_symm_app,
            HigherAlgebra.Quasicategories.edge_app_one e_γE,
            HigherAlgebra.Quasicategories.edge_app_zero e_iG]
        obtain ⟨Pu, hPul, hPur⟩ := exists_rectangle ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ A_sq)
          ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B_sq) hmatch_u
        have hA_po : IsPushoutSquare A_sq := by
          dsimp only [A_sq]; rwa [hHγE_sq]
        have hPu_out : IsPushoutSquare (outerSquareInclusion ≫ Pu) :=
          (isPushoutSquare_right_iff_outer_of_left Pu
            (hPul.symm ▸ (isPushoutSquare_braiding_iff A_sq).mpr hA_po)).mp
            (hPur.symm ▸ (isPushoutSquare_braiding_iff B_sq).mpr hB_eq)
        let Tu : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D :=
          curry ((β_ (Δ[1] : SSet.{u}) (Δ[2] : SSet.{u})).hom ≫ Pu)
        have hTu_face (i : Fin 3) (M : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D)
            (hM : (SSet.stdSimplex.δ i ⊗ₘ 𝟙 Δ[1]) ≫ Pu = M) :
            SSet.stdSimplex.δ i ≫ Tu = curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ M) := by
          apply uncurry_injective
          dsimp only [Tu]
          rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← hM, ← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ Pu) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp
        let eu_out : Edge (aE.app (op ⦋0⦌) v) ((bE ≫ G).app (op ⦋0⦌) v) :=
          Edge.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 3) ≫ Tu))
            (by
              have hd2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ Tu = SSet.yonedaEquiv.symm e_γE.edge := by
                rw [hTu_face 2 _ hPul, SymmetricCategory.symmetry_assoc, curry_uncurry]
              have h := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ _ => g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hd2
              rw [HigherAlgebra.Quasicategories.edge_app_zero] at h
              have h0 : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
                  SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ SSet.stdSimplex.δ (2 : Fin 3) :=
                LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
                  (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun (j : Fin 1) => by fin_cases j; rfl)
              rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
                ← Category.assoc, h0, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
              exact h)
            (by
              have hd0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ Tu = SSet.yonedaEquiv.symm e_iG.edge := by
                rw [hTu_face 0 _ hPur, SymmetricCategory.symmetry_assoc, curry_uncurry]
              have h := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ _ => g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hd0
              rw [HigherAlgebra.Quasicategories.edge_app_one] at h
              have h1 : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
                  SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ SSet.stdSimplex.δ (0 : Fin 3) :=
                LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
                  (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun (j : Fin 1) => by fin_cases j; rfl)
              rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
                ← Category.assoc, h1, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
              exact h)
        have heu_out_eq : homMk eu_out = homMk eu := by
          rw [heu, natTransComponent_comp, natTransComponent_natTransHom, natTransComponent_natTransHom]
          exact (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv Tu)
            (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hTu_face 2 _ hPul,
                SymmetricCategory.symmetry_assoc, curry_uncurry, Equiv.apply_symm_apply])
            (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hTu_face 0 _ hPur,
                SymmetricCategory.symmetry_assoc, curry_uncurry, Equiv.apply_symm_apply])
            (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]; rfl))).symm
        refine (isPushoutSquare_iff_of_homMk_eq heu_out_eq).mp ?_
        have heu_edge : SSet.yonedaEquiv.symm eu_out.edge = SSet.stdSimplex.δ (1 : Fin 3) ≫ Tu :=
          Equiv.symm_apply_apply SSet.yonedaEquiv _
        rw [heu_edge, hTu_face 1 _ rfl, uncurry_curry]
        exact (isPushoutSquare_braiding_iff _).mpr hPu_out
      exact isIso_cofiber_transpose_of_isPushoutSquare hD.1 hs hG hG₀ hη_cof
        (natTransComponent vE v) heu_adj heu_po
    rw [curry_uncurry, ← Category.assoc, huncurry_cof, areHomotopic_iff_nonempty_iso]
    exact ⟨asIso vE⟩

private theorem areHomotopic_cofiberOnPointedObjects_pre
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hfin : AdmitsFiniteColimits C) (hD : IsStable D)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (η_f : AdjunctionUnitTransformation f (pointedObjectsTarget C)) (hη_f : η_f.IsUnit)
    (s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u}))
    (hs : s ≫ topEdge D = 𝟙 ((ihom (Δ[1] : SSet.{u})).obj D))
    (rG : D ⟶ (arrowsFromZero D : SSet.{u}))
    (hrG : rG ≫ (arrowsFromZero D).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = 𝟙 D)
    (η_cof : AdjunctionUnitTransformation (cofiberFunctor s) (rG ≫ (arrowsFromZero D).ι))
    (hη_cof : IsCofiberUnit s η_cof) (hη_cof_unit : η_cof.IsUnit) :
    let R := fullSubcategory ((ihom C).obj D) fun x =>
      IsRightExact ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x))
    AreHomotopic (R.ι ≫ cofiberOnPointedObjects C s ≫ (pre f).app D) R.ι := by
  intro R
  let P : SSet.{u} := (pointedObjects C : SSet.{u})
  let T : P ⟶ C := pointedObjectsTarget C
  let G : D ⟶ (ihom (Δ[1] : SSet.{u})).obj D := rG ≫ (arrowsFromZero D).ι
  have hG : G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = 𝟙 D := by
    dsimp only [G]; rw [Category.assoc, hrG]
  have hG₀ (x : D _⦋0⦌) : IsPointwiseLeftKan targetVertex
      ((functionSpaceVertexEquiv _ D).symm (G.app (op ⦋0⦌) x)) :=
    (mem_fullSubcategory_obj_zero _ _).mp (rG.app (op ⦋0⦌) x).2
  have : P.Quasicategory := inferInstance
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  have : ((ihom P).obj D).Quasicategory := functorSimplicialSet_quasicategory P D
  have : (R : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have huncurry_cof {K : SSet.{u}} (H : K ⟶ (ihom C).obj D) :
      uncurry (H ≫ cofiberOnPointedObjects C s) =
        curry ((α_ (Δ[1] : SSet.{u}) P K).inv ≫ (uncurry (pointedObjects C).ι ▷ K) ≫ uncurry H) ≫
          cofiberFunctor s := by
    dsimp only [cofiberOnPointedObjects]
    rw [← Category.assoc, uncurry_natural_right]
    congr 1
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, uncurry_curry]
    rfl
  rw [← curry_uncurry (R.ι ≫ cofiberOnPointedObjects C s ≫ (pre f).app D),
    ← curry_uncurry R.ι, areHomotopic_curry_iff]
  -- Construct `initArr : C ⟶ (ihom Δ[1]).obj C` (arrows `∅ → c`).
  let arrowsFromInit := fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) fun g =>
    IsPointwiseLeftKan targetVertex ((functionSpaceVertexEquiv _ C).symm (HomotopyCategory.objEquiv g))
  obtain ⟨hC_init, -⟩ := (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C).mp hfin
  have htriv_init : trivialKanFibrations (arrowsFromInit.ι ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) C) :=
    trivialKanFibrations_evalAtVertex_one hC_init fun g => by
      change IsPointwiseLeftKan targetVertex
        ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C g)) ↔ _
      rw [Equiv.symm_apply_apply]
  obtain ⟨rInit, hrInit⟩ := exists_section_of_trivialKanFibrations htriv_init
  let initArr : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C := rInit ≫ arrowsFromInit.ι
  have hinit_ev1 : initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C = 𝟙 C := by
    dsimp only [initArr]; rw [Category.assoc, hrInit]
  have hinit_0 (c : C _⦋0⦌) :
      IsInitial C ((initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) c) := by
    have h := (isPointwiseLeftKan_targetVertex_iff _).mp
      ((mem_fullSubcategory_obj_zero _ _).mp (rInit.app (op ⦋0⦌) c).2)
    rwa [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at h
  -- Extend `η_f : 𝟙 C ⟶ f ≫ T` along `targetVertex ↪ Δ[1]` in `Fun(C, C)` to `H_unit : initArr ⟶ f ≫ P.ι`!
  let E_CC : SSet.{u} := (ihom C).obj C
  have : E_CC.Quasicategory := functorSimplicialSet_quasicategory C C
  let g_init : (Δ[1] : SSet.{u}) ⟶ E_CC := curry ((β_ C (Δ[1] : SSet.{u})).hom ≫ uncurry initArr)
  let g_pt : (Δ[1] : SSet.{u}) ⟶ E_CC := curry ((β_ C (Δ[1] : SSet.{u})).hom ≫ uncurry (f ≫ (pointedObjects C).ι))
  have hg_init_0 : IsInitial E_CC (g_init.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [isInitial_iff_isColimitDiagram_empty]
    have hcol (c : C _⦋0⦌) : IsColimitDiagram
        (((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
          SSet.const (g_init.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ≫ evalAtVertex c C) := by
      rw [Category.assoc, SSet.const_comp]
      have hv : (evalAtVertex c C).app (op ⦋0⦌) (g_init.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          (initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) c := by
        have h1 : g_init.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            functionSpaceVertexEquiv C C (initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C) := by
          apply (functionSpaceVertexEquiv C C).symm.injective
          rw [Equiv.symm_apply_apply,
            LocalEquivalences.functionSpaceVertexEquiv_symm_app]
          dsimp only [g_init]
          rw [uncurry_curry, ← Category.assoc,
            show lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
              (β_ C (Δ[1] : SSet.{u})).hom =
              lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 C) from
                CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
            ← comp_evalAtVertex]
        rw [h1, evalAtVertex_app_functionSpaceVertexEquiv]
      rw [hv]
      exact (isInitial_iff_isColimitDiagram_empty _).mp (hinit_0 c)
    exact (isColimitDiagram_functorSimplicialSet_iff _
      fun c => ⟨_, (Category.assoc _ _ _).symm, hcol c⟩).mpr hcol
  have hg_init_1 : g_init.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      functionSpaceVertexEquiv C C (𝟙 C) := by
    apply (functionSpaceVertexEquiv C C).symm.injective
    rw [Equiv.symm_apply_apply,
      LocalEquivalences.functionSpaceVertexEquiv_symm_app]
    dsimp only [g_init]
    rw [uncurry_curry, ← Category.assoc,
      show lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        (β_ C (Δ[1] : SSet.{u})).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 C) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
      ← comp_evalAtVertex, hinit_ev1]
  have hg_pt_1 : g_pt.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      functionSpaceVertexEquiv C C (f ≫ T) := by
    apply (functionSpaceVertexEquiv C C).symm.injective
    rw [Equiv.symm_apply_apply,
      LocalEquivalences.functionSpaceVertexEquiv_symm_app]
    dsimp only [g_pt]
    rw [uncurry_curry, ← Category.assoc,
      show lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        (β_ C (Δ[1] : SSet.{u})).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 C) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
      ← comp_evalAtVertex]
    rfl
  let e_η_CC : Edge (g_init.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
      (g_pt.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
    Edge.mk (SSet.yonedaEquiv (curry η_f.h))
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const,
          HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
        change functionSpaceVertexEquiv C C (SSet.ι₀ ≫ η_f.h) = _
        rw [η_f.h₀, hg_init_1])
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const,
          HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
        change functionSpaceVertexEquiv C C (SSet.ι₁ ≫ η_f.h) = _
        rw [η_f.h₁, hg_pt_1])
  obtain ⟨e_unit, he_unit⟩ := exists_arrow_edge_of_isInitial hg_init_0 e_η_CC
  -- Uncurry `e_unit` to a homotopy `H_unit : (C ⊗ R) ⊗ Δ[1] ⟶ (ihom Δ[1]).obj D` from `initR` to `ptR`!
  let U_C : (Δ[1] : SSet.{u}) ⊗ (C ⊗ Δ[1]) ⟶ C :=
    (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv ≫
    ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1]) ≫ (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
    (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge)) ≫ uncurry (𝟙 E_CC)
  let initR : C ⊗ (R : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D :=
    curry ((α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫ (uncurry initArr ▷ (R : SSet.{u})) ≫ uncurry R.ι)
  let ptR : C ⊗ (R : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D :=
    curry ((α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫ (uncurry (f ≫ (pointedObjects C).ι) ▷ (R : SSet.{u})) ≫ uncurry R.ι)
  let bR : C ⊗ (R : SSet.{u}) ⟶ D := uncurry R.ι
  have hptR_cof : ptR ≫ cofiberFunctor s =
      uncurry (R.ι ≫ cofiberOnPointedObjects C s ≫ (pre f).app D) := by
    rw [← Category.assoc, uncurry_pre_app, huncurry_cof, ← Category.assoc]
    congr 1
    apply uncurry_injective
    dsimp only [ptR]
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
      ← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ uncurry R.ι) ?_
    have h1 : ((Δ[1] : SSet.{u}) ◁ (f ▷ (R : SSet.{u}))) ≫
        (α_ (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u}) (R : SSet.{u})).inv =
        (α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫ (((Δ[1] : SSet.{u}) ◁ f) ▷ (R : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    rw [comp_whiskerRight, ← Category.assoc, ← h1]
  let H_uR : SSet.Homotopy initR ptR :=
    { h := curry ((α_ (Δ[1] : SSet.{u}) (C ⊗ (R : SSet.{u})) (Δ[1] : SSet.{u})).inv ≫
        ((α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ▷ Δ[1]) ≫
        (α_ ((Δ[1] : SSet.{u}) ⊗ C) (R : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
        (((Δ[1] : SSet.{u}) ⊗ C) ◁ (β_ (R : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
        (α_ ((Δ[1] : SSet.{u}) ⊗ C) (Δ[1] : SSet.{u}) (R : SSet.{u})).inv ≫
        ((α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).hom ▷ (R : SSet.{u})) ≫
        (U_C ▷ (R : SSet.{u})) ≫ uncurry R.ι)
      h₀ := by
        apply uncurry_injective
        dsimp only [initR]
        rw [uncurry_natural_left, uncurry_curry]
        change _ = uncurry (curry ((α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫
          (uncurry initArr ▷ (R : SSet.{u})) ≫ uncurry R.ι))
        rw [uncurry_curry]
        have h0 : lift (fst (Δ[1] : SSet.{u}) C) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫
            U_C = uncurry initArr := by
          dsimp only [U_C]
          have h1 : lift (fst (Δ[1] : SSet.{u}) C)
              (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫
              (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv ≫
              ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1]) ≫
              (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
              lift (snd _ _) (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · apply CartesianMonoidalCategory.hom_ext <;> simp
          have h2 : lift (snd (Δ[1] : SSet.{u}) C)
              (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫
              (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge)) =
              (β_ (Δ[1] : SSet.{u}) C).hom ≫ (C ◁ g_init) := by
            have h3 : lift (fst (Δ[1] : SSet.{u}) C) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
                uncurry (SSet.yonedaEquiv.symm e_unit.edge) = fst (Δ[1] : SSet.{u}) C ≫ g_init := by
              have h4 := LocalEquivalences.functionSpaceVertexEquiv_symm_app
                (SSet.yonedaEquiv.symm e_unit.edge) (stdSimplex.obj₀Equiv.symm 0)
              rw [HigherAlgebra.Quasicategories.edge_app_zero e_unit, Equiv.symm_apply_apply] at h4
              have h5 : lift (fst (Δ[1] : SSet.{u}) C) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
                  fst (Δ[1] : SSet.{u}) C ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
                apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
              rw [h5, Category.assoc, ← h4]
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simpa using h3
          calc lift (fst (Δ[1] : SSet.{u}) C) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫
                (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv ≫
                ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1]) ≫
                (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
                (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge)) ≫ uncurry (𝟙 E_CC)
              = (lift (fst (Δ[1] : SSet.{u}) C) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫
                  (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv ≫
                  ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1]) ≫
                  (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
                (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge)) ≫ uncurry (𝟙 E_CC) := by simp only [Category.assoc]
            _ = (lift (snd _ _) (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫
                  (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge))) ≫ uncurry (𝟙 E_CC) := by rw [h1, Category.assoc]
            _ = (β_ (Δ[1] : SSet.{u}) C).hom ≫ (C ◁ g_init) ≫ uncurry (𝟙 E_CC) := by rw [h2, Category.assoc]
            _ = uncurry initArr := by
                  rw [← uncurry_natural_left, Category.comp_id]
                  dsimp only [g_init]
                  rw [uncurry_curry, SymmetricCategory.symmetry_assoc]
        have hl : ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫
            (α_ (Δ[1] : SSet.{u}) (C ⊗ (R : SSet.{u})) (Δ[1] : SSet.{u})).inv ≫
            ((α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ▷ Δ[1]) ≫
            (α_ ((Δ[1] : SSet.{u}) ⊗ C) (R : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
            (((Δ[1] : SSet.{u}) ⊗ C) ◁ (β_ (R : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
            (α_ ((Δ[1] : SSet.{u}) ⊗ C) (Δ[1] : SSet.{u}) (R : SSet.{u})).inv ≫
            ((α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).hom ▷ (R : SSet.{u})) =
            (α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫
              (lift (fst _ _) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ▷ (R : SSet.{u})) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₀]
            · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
          · simp [SSet.ι₀]
        calc ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫ _
            = (((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫
                (α_ (Δ[1] : SSet.{u}) (C ⊗ (R : SSet.{u})) (Δ[1] : SSet.{u})).inv ≫
                ((α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ▷ Δ[1]) ≫
                (α_ ((Δ[1] : SSet.{u}) ⊗ C) (R : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
                (((Δ[1] : SSet.{u}) ⊗ C) ◁ (β_ (R : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
                (α_ ((Δ[1] : SSet.{u}) ⊗ C) (Δ[1] : SSet.{u}) (R : SSet.{u})).inv ≫
                ((α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).hom ▷ (R : SSet.{u}))) ≫
              (U_C ▷ (R : SSet.{u})) ≫ uncurry R.ι := by simp only [Category.assoc]
          _ = (α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫
                (uncurry initArr ▷ (R : SSet.{u})) ≫ uncurry R.ι := by
                rw [hl, Category.assoc, ← Category.assoc _ (U_C ▷ _), ← comp_whiskerRight, h0]
      h₁ := by
        apply uncurry_injective
        dsimp only [ptR]
        rw [uncurry_natural_left, uncurry_curry]
        change _ = uncurry (curry ((α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫
          (uncurry (f ≫ (pointedObjects C).ι) ▷ (R : SSet.{u})) ≫ uncurry R.ι))
        rw [uncurry_curry]
        have h1_u : lift (fst (Δ[1] : SSet.{u}) C) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
            U_C = uncurry (f ≫ (pointedObjects C).ι) := by
          dsimp only [U_C]
          have h1 : lift (fst (Δ[1] : SSet.{u}) C)
              (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
              (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv ≫
              ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1]) ≫
              (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
              lift (snd _ _) (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · apply CartesianMonoidalCategory.hom_ext <;> simp
          have h2 : lift (snd (Δ[1] : SSet.{u}) C)
              (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
              (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge)) =
              (β_ (Δ[1] : SSet.{u}) C).hom ≫ (C ◁ g_pt) := by
            have h3 : lift (fst (Δ[1] : SSet.{u}) C) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
                uncurry (SSet.yonedaEquiv.symm e_unit.edge) = fst (Δ[1] : SSet.{u}) C ≫ g_pt := by
              have h4 := LocalEquivalences.functionSpaceVertexEquiv_symm_app
                (SSet.yonedaEquiv.symm e_unit.edge) (stdSimplex.obj₀Equiv.symm 1)
              rw [HigherAlgebra.Quasicategories.edge_app_one e_unit, Equiv.symm_apply_apply] at h4
              have h5 : lift (fst (Δ[1] : SSet.{u}) C) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
                  fst (Δ[1] : SSet.{u}) C ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
                apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
              rw [h5, Category.assoc, ← h4]
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simpa using h3
          calc lift (fst (Δ[1] : SSet.{u}) C) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
                (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv ≫
                ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1]) ≫
                (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
                (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge)) ≫ uncurry (𝟙 E_CC)
              = (lift (fst (Δ[1] : SSet.{u}) C) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
                  (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv ≫
                  ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1]) ≫
                  (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
                (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge)) ≫ uncurry (𝟙 E_CC) := by simp only [Category.assoc]
            _ = (lift (snd _ _) (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
                  (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge))) ≫ uncurry (𝟙 E_CC) := by rw [h1, Category.assoc]
            _ = (β_ (Δ[1] : SSet.{u}) C).hom ≫ (C ◁ g_pt) ≫ uncurry (𝟙 E_CC) := by rw [h2, Category.assoc]
            _ = uncurry (f ≫ (pointedObjects C).ι) := by
                  rw [← uncurry_natural_left, Category.comp_id]
                  dsimp only [g_pt]
                  rw [uncurry_curry, SymmetricCategory.symmetry_assoc]
        have hl : ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫
            (α_ (Δ[1] : SSet.{u}) (C ⊗ (R : SSet.{u})) (Δ[1] : SSet.{u})).inv ≫
            ((α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ▷ Δ[1]) ≫
            (α_ ((Δ[1] : SSet.{u}) ⊗ C) (R : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
            (((Δ[1] : SSet.{u}) ⊗ C) ◁ (β_ (R : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
            (α_ ((Δ[1] : SSet.{u}) ⊗ C) (Δ[1] : SSet.{u}) (R : SSet.{u})).inv ≫
            ((α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).hom ▷ (R : SSet.{u})) =
            (α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫
              (lift (fst _ _) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ▷ (R : SSet.{u})) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₁]
            · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
          · simp [SSet.ι₁]
        calc ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫ _
            = (((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫
                (α_ (Δ[1] : SSet.{u}) (C ⊗ (R : SSet.{u})) (Δ[1] : SSet.{u})).inv ≫
                ((α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ▷ Δ[1]) ≫
                (α_ ((Δ[1] : SSet.{u}) ⊗ C) (R : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
                (((Δ[1] : SSet.{u}) ⊗ C) ◁ (β_ (R : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
                (α_ ((Δ[1] : SSet.{u}) ⊗ C) (Δ[1] : SSet.{u}) (R : SSet.{u})).inv ≫
                ((α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).hom ▷ (R : SSet.{u}))) ≫
              (U_C ▷ (R : SSet.{u})) ≫ uncurry R.ι := by simp only [Category.assoc]
          _ = (α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫
                (uncurry (f ≫ (pointedObjects C).ι) ▷ (R : SSet.{u})) ≫ uncurry R.ι := by
                rw [hl, Category.assoc, ← Category.assoc _ (U_C ▷ _), ← comp_whiskerRight, h1_u]
      rel := ((Subcomplex.isInitialBot (X := C ⊗ (R : SSet.{u}))).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  -- Compare `initR` with `bR ≫ G` in `arrowsFromZero D` over `bR`, then compose with `H_uR ≫ cofiberFunctor s`!
  have hinitR_mem : Subcomplex.range initR ≤ arrowsFromZero D := by
    refine range_le_fullSubcategory_of_vertices _ _ fun v => ?_
    let c : C _⦋0⦌ := (fst C (R : SSet.{u})).app (op ⦋0⦌) v
    let Fv : (R : SSet.{u}) _⦋0⦌ := (snd C (R : SSet.{u})).app (op ⦋0⦌) v
    refine (isPointwiseLeftKan_targetVertex_iff_isZero hD.1 _).mpr ?_
    have h0 : ((functionSpaceVertexEquiv _ D).symm (initR.app (op ⦋0⦌) v)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) =
        ((functionSpaceVertexEquiv C D).symm Fv.val).app (op ⦋0⦌)
          ((initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) c) := by
      rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app initR v]
      dsimp only [initR]
      rw [uncurry_curry]
      have hcomp : lift (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
          (SSet.const (X := (Δ[0] : SSet.{u})) v) ≫
          (α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫ (uncurry initArr ▷ (R : SSet.{u})) ≫ uncurry R.ι =
          SSet.const (((functionSpaceVertexEquiv C D).symm Fv.val).app (op ⦋0⦌)
            ((initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) c)) := by
        have h1 : lift (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
            (SSet.const (X := (Δ[0] : SSet.{u})) v) ≫
            (α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫ (uncurry initArr ▷ (R : SSet.{u})) =
            lift (SSet.const ((initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) c))
              (SSet.const Fv) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              CartesianMonoidalCategory.lift_fst]
            have hl : lift (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
                (SSet.const (X := (Δ[0] : SSet.{u})) v) ≫
                (α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫ fst _ _ =
                SSet.const c ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 C) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [SSet.comp_const]
              · simp only [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_snd]
                rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.const_comp]; rfl
            rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), hl,
              Category.assoc, ← comp_evalAtVertex, SSet.const_comp]
          · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              CartesianMonoidalCategory.associator_inv_snd]
            rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.const_comp]; rfl
        rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), h1]
        have h2 : lift (SSet.const (X := (Δ[0] : SSet.{u})) ((initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) c))
            (SSet.const (X := (Δ[0] : SSet.{u})) Fv) ≫ uncurry R.ι =
            SSet.const (X := (Δ[0] : SSet.{u})) ((initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) c) ≫
              (functionSpaceVertexEquiv C D).symm Fv.val := by
          have h3 : lift (SSet.const (X := (Δ[0] : SSet.{u})) ((initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) c))
              (SSet.const (X := (Δ[0] : SSet.{u})) Fv) =
              SSet.const (X := (Δ[0] : SSet.{u})) ((initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) c) ≫
                lift (𝟙 C) (SSet.const (X := C) Fv) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          rw [h3, Category.assoc]
          have h4 : uncurry R.ι = (C ◁ R.ι) ≫ uncurry (𝟙 ((ihom C).obj D)) := by
            rw [← uncurry_natural_left, Category.comp_id]
          have hsymm : (functionSpaceVertexEquiv C D).symm Fv.val =
              lift (𝟙 C) (SSet.const (X := C) Fv.val) ≫ uncurry (𝟙 ((ihom C).obj D)) :=
            LocalEquivalences.functionSpaceVertexEquiv_symm_app (𝟙 ((ihom C).obj D)) Fv.val
          rw [h4, hsymm, ← Category.assoc, ← Category.assoc,
            ← Category.assoc (SSet.const (X := (Δ[0] : SSet.{u})) _)]
          refine congrArg (· ≫ uncurry (𝟙 ((ihom C).obj D))) ?_
          rw [Category.assoc]
          refine congrArg (_ ≫ ·) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
        rw [h2, SSet.const_comp]
      have hfac : lift (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
          (SSet.const (X := (Δ[0] : SSet.{u})) v) =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
            lift (𝟙 Δ[1]) (SSet.const (X := (Δ[1] : SSet.{u})) v) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
            SSet.comp_const]
      rw [hfac, Category.assoc] at hcomp
      have hcomp' := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ D =>
        k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hcomp
      simpa [SSet.const_comp] using hcomp'
    change IsZero D (((functionSpaceVertexEquiv _ D).symm (initR.app (op ⦋0⦌) v)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))
    rw [h0]
    obtain ⟨zD, hzD⟩ := hD.1
    have hFrex : IsRightExact ((functionSpaceVertexEquiv C D).symm Fv.val) :=
      (mem_fullSubcategory_obj_zero _ _).mp Fv.property
    exact isZero_of_isFinal hzD
      (((isRightExact_iff_isExcisive_and_initial_to_final hfin hD).mp hFrex).2 _ (hinit_0 c))
  have hinitR_ev1 : initR ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = bR := by
    rw [comp_evalAtVertex]
    dsimp only [initR, bR]
    rw [uncurry_curry]
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫
        (α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫ (uncurry initArr ▷ (R : SSet.{u})) =
        (initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C) ▷ (R : SSet.{u}) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
        have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫
            (α_ (Δ[1] : SSet.{u}) C (R : SSet.{u})).inv ≫ fst _ _ =
            fst C (R : SSet.{u}) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 C) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), h2,
          Category.assoc, ← comp_evalAtVertex]
      · simp
    rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), h1, hinit_ev1,
      id_whiskerRight, Category.id_comp]
  let initR_sub : C ⊗ (R : SSet.{u}) ⟶ (arrowsFromZero D : SSet.{u}) := Subcomplex.lift initR hinitR_mem
  let bRG_sub : C ⊗ (R : SSet.{u}) ⟶ (arrowsFromZero D : SSet.{u}) := bR ≫ rG
  have heq_subR : bRG_sub ≫ (arrowsFromZero D).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D =
      initR_sub ≫ (arrowsFromZero D).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D := by
    dsimp only [initR_sub, bRG_sub]
    rw [Subcomplex.lift_ι_assoc, hinitR_ev1, Category.assoc, hrG, Category.comp_id]
  obtain ⟨kR, hkR₀, hkR₁, hkR_ev1⟩ := Fibrations.exists_cylinder_lift_of_trivialKanFibrations
    (trivialKanFibrations_arrowsFromZero hD.1) heq_subR
  let H_GiR : SSet.Homotopy (bR ≫ G) initR :=
    { h := kR ≫ (arrowsFromZero D).ι
      h₀ := by rw [← Category.assoc, hkR₀]; rfl
      h₁ := by rw [← Category.assoc, hkR₁]; exact Subcomplex.lift_ι initR hinitR_mem
      rel := ((Subcomplex.isInitialBot (X := C ⊗ (R : SSet.{u}))).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  -- Counit `(bR ≫ G) ≫ cofiberFunctor s ⟶ bR` is an iso (because `G` is fully faithful!).
  have hcounit_iso : IsIso (natTransWhiskerLeft bR (Category.assoc bR G (cofiberFunctor s)).symm
      (Category.comp_id bR) hη_cof_unit.counit) := by
    rw [isIso_iff_isIso_natTransComponent]
    intro v
    rw [natTransComponent_whiskerLeft_eq]
    have hG_ff : SimplicialMap.IsFullyFaithful G := by
      let G' : D ⟶ (arrowsFromZero D : SSet.{u}) := rG
      have htr : SimplicialMap.IsCategoricalEquivalence ((arrowsFromZero D).ι ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D) :=
        SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalence_of_rlp_monomorphisms (by
            rw [SSet.rlp_monomorphisms]; exact trivialKanFibrations_arrowsFromZero hD.1))
      have hG' : SimplicialMap.IsCategoricalEquivalence G' :=
        SimplicialMap.IsCategoricalEquivalence.of_postcomp htr (by
          rw [hrG]; exact SimplicialMap.IsCategoricalEquivalence.id D)
      exact ((SimplicialMap.isGeometricEquivalence_iff G').mp hG').1.comp
        (isFullyFaithful_fullSubcategory_ι _)
    -- `isIso_cofiber_transpose_of_isPushoutSquare` applied to `𝟙 (G d)` gives `IsIso (counit d)`!
    have hc_d : IsIso (natTransComponent hη_cof_unit.counit (bR.app (op ⦋0⦌) v)) := by
      obtain ⟨adj_c, -, hadj_cc⟩ := exists_adjunction_natTransComponent hη_cof_unit
      have hG_ord := hG_ff.ordinary.some
      let : (mapHomotopyCategory G).Full := hG_ord.full
      let : (mapHomotopyCategory G).Faithful := hG_ord.faithful
      have : IsIso adj_c.counit := inferInstance
      have : IsIso (adj_c.counit.app (mk (bR.app (op ⦋0⦌) v))) := inferInstance
      rwa [hadj_cc] at this
    infer_instance
  -- Form `β : bR ⟶ ptR ≫ cofiberFunctor s` and verify `IsIso β` pointwise!
  let β_map : functorHomotopyObj bR ⟶ functorHomotopyObj (ptR ≫ cofiberFunctor s) :=
    inv (natTransWhiskerLeft bR (Category.assoc bR G (cofiberFunctor s)).symm
      (Category.comp_id bR) hη_cof_unit.counit) ≫
    natTransWhiskerRight (cofiberFunctor s) rfl rfl (natTransHom H_GiR ≫ natTransHom H_uR)
  have hβ_iso : IsIso β_map := by
    -- Since `inv counit` and `H_GiR` are isomorphisms, it suffices to show `cofiberFunctor s` on `H_uR` is an iso!
    have hGiR_iso : IsIso (natTransHom H_GiR) :=
      isIso_natTransHom_of_arrowsFromZero_lift hD.1
        (by dsimp only [bRG_sub, G]; rw [Category.assoc])
        (Subcomplex.lift_ι initR hinitR_mem)
        (by rw [Category.assoc, hG, Category.comp_id]) hinitR_ev1
        hkR₀ hkR₁ hkR_ev1 H_GiR rfl
    have hHuR_cof_iso : IsIso (natTransWhiskerRight (cofiberFunctor s) rfl rfl (natTransHom H_uR)) := by
      rw [isIso_iff_isIso_natTransComponent]
      intro ⟨c, Fv⟩
      let F : C ⟶ D := (functionSpaceVertexEquiv C D).symm Fv.val
      have hFrex : IsRightExact F := (mem_fullSubcategory_obj_zero _ _).mp Fv.property
      have hFpo : PreservesPushouts F :=
        (isExcisive_iff_preservesPushouts hD).mp
          ((isRightExact_iff_isExcisive_and_initial_to_final hfin hD).mp hFrex).1
      -- The square `σ_c : Q ⟶ C` of `U_C` at `c` is a pushout square by `isPushoutSquare_freePointing_unit_square`!
      let σ_c : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
        lift (fst _ _) (lift (SSet.const c) (snd _ _)) ≫ U_C
      have hσ_c_po : IsPushoutSquare σ_c := by
        rw [← isPushoutSquare_braiding_iff]
        have hbot_c : squareBottomEdge σ_c =
            (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (f.app (op ⦋0⦌) c).val := by
          dsimp only [σ_c, squareBottomEdge]
          have h1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
              lift (fst _ _) (lift (SSet.const c) (snd _ _)) =
              lift (𝟙 Δ[1]) (SSet.const c) ≫
                lift (fst _ _) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc, h1, Category.assoc]
          have h1_u : lift (fst (Δ[1] : SSet.{u}) C)
              (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫ U_C =
              uncurry (f ≫ (pointedObjects C).ι) := by
            dsimp only [U_C]
            have h2 : lift (fst (Δ[1] : SSet.{u}) C)
                (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
                (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv ≫
                ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1]) ≫
                (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
                lift (snd _ _) (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp
              · apply CartesianMonoidalCategory.hom_ext <;> simp
            have h3 : lift (snd (Δ[1] : SSet.{u}) C)
                (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
                (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge)) =
                (β_ (Δ[1] : SSet.{u}) C).hom ≫ (C ◁ g_pt) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp
              · have h4 := LocalEquivalences.functionSpaceVertexEquiv_symm_app
                  (SSet.yonedaEquiv.symm e_unit.edge) (stdSimplex.obj₀Equiv.symm 1)
                rw [HigherAlgebra.Quasicategories.edge_app_one e_unit, Equiv.symm_apply_apply] at h4
                have h5 : lift (fst (Δ[1] : SSet.{u}) C) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
                    fst (Δ[1] : SSet.{u}) C ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
                  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
                simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                  CartesianMonoidalCategory.lift_snd_assoc]
                rw [h5, Category.assoc, ← h4]
                simp only [CartesianMonoidalCategory.braiding_hom_snd_assoc]
            calc lift (fst (Δ[1] : SSet.{u}) C) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
                  (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv ≫
                  ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1]) ≫
                  (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
                  (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge)) ≫ uncurry (𝟙 E_CC)
                = (lift (fst (Δ[1] : SSet.{u}) C) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
                    (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv ≫
                    ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1]) ≫
                    (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
                  (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge)) ≫ uncurry (𝟙 E_CC) := by simp only [Category.assoc]
              _ = (lift (snd _ _) (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
                    (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge))) ≫ uncurry (𝟙 E_CC) := by rw [h2, Category.assoc]
              _ = (β_ (Δ[1] : SSet.{u}) C).hom ≫ (C ◁ g_pt) ≫ uncurry (𝟙 E_CC) := by rw [h3, Category.assoc]
              _ = uncurry (f ≫ (pointedObjects C).ι) := by
                    rw [← uncurry_natural_left, Category.comp_id]
                    dsimp only [g_pt]
                    rw [uncurry_curry, SymmetricCategory.symmetry_assoc]
          rw [h1_u, ← LocalEquivalences.functionSpaceVertexEquiv_symm_app]
          rfl
        have h0_u : lift (fst (Δ[1] : SSet.{u}) C)
            (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫ U_C =
            uncurry initArr := by
          dsimp only [U_C]
          have h2 : (((lift (fst (Δ[1] : SSet.{u}) C)
              (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫
              (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv) ≫
              ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1])) ≫
              (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom) =
              lift (snd _ _) (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h2,
            ← Category.assoc (lift _ _) (C ◁ _)]
          have h3 : lift (snd (Δ[1] : SSet.{u}) C)
              (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫
              (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge)) =
              (β_ (Δ[1] : SSet.{u}) C).hom ≫ (C ◁ g_init) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · have h4 := LocalEquivalences.functionSpaceVertexEquiv_symm_app
                (SSet.yonedaEquiv.symm e_unit.edge) (stdSimplex.obj₀Equiv.symm 0)
              rw [HigherAlgebra.Quasicategories.edge_app_zero e_unit, Equiv.symm_apply_apply] at h4
              have h5 : lift (fst (Δ[1] : SSet.{u}) C) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
                  fst (Δ[1] : SSet.{u}) C ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
                apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
              simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                CartesianMonoidalCategory.lift_snd_assoc]
              rw [h5, Category.assoc, ← h4]
              simp only [CartesianMonoidalCategory.braiding_hom_snd_assoc]
          rw [h3, Category.assoc, ← uncurry_natural_left, Category.comp_id]
          dsimp only [g_init]
          rw [uncurry_curry, SymmetricCategory.symmetry_assoc]
        have h01_c : ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_c).app (op ⦋0⦌) (squareShapeVertex 0 1) = c := by
          have hl : SSet.const (X := (Δ[0] : SSet.{u})) (squareShapeVertex 0 1) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_c =
              SSet.const (X := (Δ[0] : SSet.{u})) c := by
            dsimp only [σ_c]
            have h1 : (SSet.const (X := (Δ[0] : SSet.{u})) (squareShapeVertex 0 1) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
                lift (fst _ _) (lift (SSet.const c) (snd _ _)) =
                SSet.const (X := (Δ[0] : SSet.{u})) ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), c) : ((Δ[1] : SSet.{u}) ⊗ C) _⦋0⦌) ≫
                  lift (fst _ _) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [SSet.comp_const, SSet.const_comp]; rfl
              · apply CartesianMonoidalCategory.hom_ext
                · simp [SSet.comp_const, SSet.const_comp]; rfl
                · simp [SSet.comp_const, SSet.const_comp]; rfl
            rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, h0_u]
            have h3 : SSet.const (X := (Δ[0] : SSet.{u})) ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), c) : ((Δ[1] : SSet.{u}) ⊗ C) _⦋0⦌) =
                SSet.const (X := (Δ[0] : SSet.{u})) c ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 C) := by
              apply CartesianMonoidalCategory.hom_ext <;> (simp [SSet.comp_const]; rfl)
            rw [h3, Category.assoc, ← comp_evalAtVertex, hinit_ev1, Category.comp_id]
          have hl' := congrArg SSet.yonedaEquiv hl
          rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hl'
          exact hl'
        have h11_c : ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_c).app (op ⦋0⦌) (squareShapeVertex 1 1) =
            (f ≫ pointedObjectsTarget C).app (op ⦋0⦌) c := by
          have h1 := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ C =>
            g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hbot_c
          have hlhs : ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (f.app (op ⦋0⦌) c).val).app
              (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = (f ≫ pointedObjectsTarget C).app (op ⦋0⦌) c := by
            rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]; rfl
          exact h1.trans hlhs
        refine isPushoutSquare_freePointing_unit_square hfin hη_f c
          ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_c) ?_ h01_c ?_ h11_c ?_ ?_
        · have hl : SSet.const (X := (Δ[0] : SSet.{u})) (squareShapeVertex 0 0) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_c =
              SSet.const (X := (Δ[0] : SSet.{u})) ((initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) c) := by
            dsimp only [σ_c]
            have h1 : (SSet.const (X := (Δ[0] : SSet.{u})) (squareShapeVertex 0 0) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
                lift (fst _ _) (lift (SSet.const c) (snd _ _)) =
                SSet.const (X := (Δ[0] : SSet.{u})) ((stdSimplex.obj₀Equiv.symm (0 : Fin 2), c) : ((Δ[1] : SSet.{u}) ⊗ C) _⦋0⦌) ≫
                  lift (fst _ _) (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [SSet.comp_const, SSet.const_comp]; rfl
              · apply CartesianMonoidalCategory.hom_ext
                · simp [SSet.comp_const, SSet.const_comp]; rfl
                · simp [SSet.comp_const, SSet.const_comp]; rfl
            rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, h0_u]
            have h3 : SSet.const (X := (Δ[0] : SSet.{u})) ((stdSimplex.obj₀Equiv.symm (0 : Fin 2), c) : ((Δ[1] : SSet.{u}) ⊗ C) _⦋0⦌) =
                SSet.const (X := (Δ[0] : SSet.{u})) c ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 C) := by
              apply CartesianMonoidalCategory.hom_ext <;> (simp [SSet.comp_const]; rfl)
            rw [h3, Category.assoc, ← comp_evalAtVertex, SSet.const_comp]
          have h0 : ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_c).app (op ⦋0⦌) (squareShapeVertex 0 0) =
              (initArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) c := by
            have hl' := congrArg SSet.yonedaEquiv hl
            rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hl'
            exact hl'
          exact h0.symm ▸ hinit_0 c
        · have h0 := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ C =>
            g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hbot_c
          have hfin_f : IsFinal C (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
              (f.app (op ⦋0⦌) c).val).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
            have h := PointedGroupEMDefinition.pointedObjects_source_isFinal (f.app (op ⦋0⦌) c)
            change IsFinal C ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌)
              (f.app (op ⦋0⦌) c).val) at h
            rwa [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C)
              (f.app (op ⦋0⦌) c).val, evalAtVertex_app_functionSpaceVertexEquiv] at h
          exact (h0.symm : _ = _) ▸ hfin_f
        · refine ⟨eqToIso ?hr, eqToHom_map (mapHomotopyCategory (pointedObjectsTarget C)) ?hr⟩
          exact congrArg mk (Subtype.ext (by
            change functionSpaceVertexEquiv _ C (squareBottomEdge σ_c) = (f.app (op ⦋0⦌) c).val
            rw [hbot_c, Equiv.apply_symm_apply]))
        · -- `squareRightEdge σ_c` is `lift (SSet.const c) (𝟙 Δ[1]) ≫ η_f.h`!
          change Represents (squareRightEdge σ_c) _
          have hr_c : squareRightEdge σ_c = lift (SSet.const c) (𝟙 Δ[1]) ≫ η_f.h := by
            dsimp only [σ_c, squareRightEdge, U_C]
            have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫
                lift (fst _ _) (lift (SSet.const c) (snd _ _)) ≫
                (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv ≫
                ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1]) ≫
                (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
                lift (SSet.const c) (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp
              · apply CartesianMonoidalCategory.hom_ext <;> simp
            rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
              ← Category.assoc]
            have h1' : (((lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫
                lift (fst (Δ[1] : SSet.{u}) Δ[1]) (lift (SSet.const c) (snd (Δ[1] : SSet.{u}) Δ[1]))) ≫
                (α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).inv) ≫
                ((β_ (Δ[1] : SSet.{u}) C).hom ▷ Δ[1])) ≫
                (α_ C (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
                lift (SSet.const c) (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) := by
              simpa only [Category.assoc] using h1
            rw [h1', Category.assoc, ← Category.assoc (lift _ _) (C ◁ _)]
            have h2 : lift (SSet.const c) (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) ≫
                (C ◁ uncurry (SSet.yonedaEquiv.symm e_unit.edge)) =
                lift (SSet.const c) (curry η_f.h) := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
                  CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
              · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                  CartesianMonoidalCategory.lift_snd]
                rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, ← comp_evalAtVertex,
                  SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, he_unit]
                change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry η_f.h)) = curry η_f.h
                exact Equiv.symm_apply_apply _ _
            rw [h2]
            have h3 : lift (SSet.const c) (curry η_f.h) =
                lift (SSet.const c) (𝟙 Δ[1]) ≫ (C ◁ curry η_f.h) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp
            rw [h3, Category.assoc, ← uncurry_natural_left, Category.comp_id, uncurry_curry]
          let eη := SliceClassification.homEdge η_f c
          have hcast : ∀ {a b a' b' : C _⦋0⦌} (e : Edge a b) (ha : a' = a) (hb : b' = b),
              homMk (Edge.mk e.edge (e.src_eq.trans ha.symm) (e.tgt_eq.trans hb.symm)) =
                eqToHom (congrArg mk ha) ≫ homMk e ≫ eqToHom (congrArg mk hb.symm) := by
            rintro a b _ _ ⟨edge, hs, ht⟩ rfl rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            rfl
          refine ⟨Edge.mk eη.edge (eη.src_eq.trans h01_c.symm) (eη.tgt_eq.trans h11_c.symm),
            (SliceClassification.homEdge_yoneda η_f c).trans hr_c.symm, ?_⟩
          rw [hcast eη h01_c h11_c, ← natTransComponent_natTransHom]
      -- Now paste `σ_c ≫ F` (pushout!) with the cofiber unit square of `ptR(c, Fv)`!
      have hFσc_po : IsPushoutSquare (σ_c ≫ F) := by
        unfold IsPushoutSquare at hσ_c_po ⊢
        simpa only [Category.assoc] using hFpo (horn20RightConeIsoSquare.hom ≫ σ_c) hσ_c_po
      -- By `isIso_cofiber_transpose_of_isPushoutSquare`: `cofiberFunctor s (H_uR(c, Fv))` corresponds under `cofib ⊣ G`
      -- to `H_uR(c, Fv) ≫ η_cof(ptR(c, Fv)) : initR(c, Fv) ⟶ G(cofib(ptR(c, Fv)))`!
      let v_cF : (C ⊗ (R : SSet.{u})) _⦋0⦌ := (c, Fv)
      let e_u := SliceClassification.homEdge H_uR v_cF
      let e_ηp := SliceClassification.homEdge η_cof (ptR.app (op ⦋0⦌) v_cF)
      have heu_sq : uncurry (SSet.yonedaEquiv.symm e_u.edge) = σ_c ≫ F := by
        dsimp only [e_u]
        rw [SliceClassification.homEdge_yoneda]
        dsimp only [v_cF, H_uR, σ_c, F]
        rw [uncurry_natural_left, uncurry_curry]
        simp only [← Category.assoc]
        rw [uncurry_whiskerRight_UC_aux U_C v_cF c Fv rfl rfl]
        have h2 : lift (lift (fst _ _) (lift (SSet.const c) (snd _ _)) ≫ U_C) (SSet.const Fv) =
            (lift (fst _ _) (lift (SSet.const c) (snd _ _)) ≫ U_C) ≫ lift (𝟙 C) (SSet.const Fv) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [h2, Category.assoc]
        have h3 : lift (𝟙 C) (SSet.const Fv) ≫ uncurry R.ι =
            lift (𝟙 C) (SSet.const Fv.val) ≫ uncurry (𝟙 ((ihom C).obj D)) := by
          have h4 : uncurry R.ι = (C ◁ R.ι) ≫ uncurry (𝟙 ((ihom C).obj D)) := by
            rw [← uncurry_natural_left, Category.comp_id]
          rw [h4, ← Category.assoc]
          refine congrArg (· ≫ _) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
        rw [h3]
        exact congrArg ((lift (fst _ _) (lift (SSet.const c) (snd _ _)) ≫ U_C) ≫ ·)
          (LocalEquivalences.functionSpaceVertexEquiv_symm_app (𝟙 ((ihom C).obj D)) Fv.val).symm
      -- Paste `σ_c ≫ F` with `e_ηp` (which is a pushout square!) to get a pushout square representing `e_u ≫ e_ηp`!
      let A_sq := uncurry (SSet.yonedaEquiv.symm e_u.edge)
      let B_sq := uncurry (SSet.yonedaEquiv.symm e_ηp.edge)
      have hB_po : IsPushoutSquare B_sq := by
        obtain ⟨H, h₁, h₂⟩ := hη_cof
        have hB_eq : B_sq = (functionSpaceVertexEquiv _ D).symm
            ((squaresOfHomotopy η_cof.h).app (op ⦋0⦌) (ptR.app (op ⦋0⦌) v_cF)) := by
          dsimp only [B_sq, e_ηp]
          rw [SliceClassification.homEdge_yoneda]
          exact (functionSpaceVertexEquiv_symm_squaresOfHomotopy η_cof.h _).symm
        rw [hB_eq]
        refine isPushoutSquare_of_homotopy H (by change _ = fst _ _ ≫ s ≫ topEdge D; rw [h₁, hs, Category.comp_id])
          (by rw [h₂, Category.assoc]) (ptR.app (op ⦋0⦌) v_cF) ?_ ?_ ?_
        · have h := ((mem_fullSubcategory_obj_zero _ _).mp (s.app (op ⦋0⦌) (ptR.app (op ⦋0⦌) v_cF)).2).1
          rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at h
          exact h.2
        · rw [squaresOfHomotopy_evalAtVertex, reassoc_of% η_cof.h₁]
          have h := (isPointwiseLeftKan_targetVertex_iff_isZero hD.1 _).mp
            (hG₀ ((cofiberFunctor s).app (op ⦋0⦌) (ptR.app (op ⦋0⦌) v_cF)))
          rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at h
          exact h.2
        · exact ((mem_fullSubcategory_obj_zero _ _).mp (s.app (op ⦋0⦌) (ptR.app (op ⦋0⦌) v_cF)).2).2
      have hmatch_R : squareRightEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ A_sq) =
          squareLeftEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B_sq) := by
        dsimp only [A_sq, B_sq, squareRightEdge, squareLeftEdge]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom,
          ← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom,
          ← LocalEquivalences.functionSpaceVertexEquiv_symm_app,
          ← LocalEquivalences.functionSpaceVertexEquiv_symm_app,
          HigherAlgebra.Quasicategories.edge_app_one e_u,
          HigherAlgebra.Quasicategories.edge_app_zero e_ηp]
        rfl
      obtain ⟨PR, hPRl, hPRr⟩ := exists_rectangle ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ A_sq)
        ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B_sq) hmatch_R
      have hA_sq_po : IsPushoutSquare A_sq := by
        dsimp only [A_sq]; rwa [heu_sq]
      have hPR_out : IsPushoutSquare (outerSquareInclusion ≫ PR) :=
        (isPushoutSquare_right_iff_outer_of_left PR
          (hPRl.symm ▸ (isPushoutSquare_braiding_iff A_sq).mpr hA_sq_po)).mp
          (hPRr.symm ▸ (isPushoutSquare_braiding_iff B_sq).mpr hB_po)
      let TR : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D :=
        curry ((β_ (Δ[1] : SSet.{u}) (Δ[2] : SSet.{u})).hom ≫ PR)
      have hTR_face (i : Fin 3) (M : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D)
          (hM : (SSet.stdSimplex.δ i ⊗ₘ 𝟙 Δ[1]) ≫ PR = M) :
          SSet.stdSimplex.δ i ≫ TR = curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ M) := by
        apply uncurry_injective
        dsimp only [TR]
        rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← hM, ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ PR) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp
      let eR_out : Edge (initR.app (op ⦋0⦌) v_cF)
          (G.app (op ⦋0⦌) ((cofiberFunctor s).app (op ⦋0⦌) (ptR.app (op ⦋0⦌) v_cF))) :=
        Edge.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 3) ≫ TR))
          (by
            have hd2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ TR = SSet.yonedaEquiv.symm e_u.edge := by
              rw [hTR_face 2 _ hPRl, SymmetricCategory.symmetry_assoc, curry_uncurry]
            have h := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ _ => g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hd2
            rw [HigherAlgebra.Quasicategories.edge_app_zero] at h
            have h0 : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
                SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ SSet.stdSimplex.δ (2 : Fin 3) :=
              LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
                (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun (j : Fin 1) => by fin_cases j; rfl)
            rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
              ← Category.assoc, h0, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
            exact h)
          (by
            have hd0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ TR = SSet.yonedaEquiv.symm e_ηp.edge := by
              rw [hTR_face 0 _ hPRr, SymmetricCategory.symmetry_assoc, curry_uncurry]
            have h := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ _ => g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hd0
            rw [HigherAlgebra.Quasicategories.edge_app_one] at h
            have h1 : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
                SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ SSet.stdSimplex.δ (0 : Fin 3) :=
              LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
                (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun (j : Fin 1) => by fin_cases j; rfl)
            rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
              ← Category.assoc, h1, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
            exact h)
      have heR_eq : homMk eR_out =
          natTransComponent (natTransHom η_cof) (initR.app (op ⦋0⦌) v_cF) ≫
            (mapHomotopyCategory G).map
              (natTransComponent (natTransWhiskerRight (cofiberFunctor s) rfl rfl (natTransHom H_uR)) v_cF) := by
        have h1 : homMk eR_out = homMk e_u ≫ homMk e_ηp :=
          (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv TR)
            (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hTR_face 2 _ hPRl,
                SymmetricCategory.symmetry_assoc, curry_uncurry, Equiv.apply_symm_apply])
            (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hTR_face 0 _ hPRr,
                SymmetricCategory.symmetry_assoc, curry_uncurry, Equiv.apply_symm_apply])
            (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]; rfl))).symm
        rw [h1, natTransComponent_whiskerRight, natTransComponent_natTransHom]
        have hnat := natTransComponent_unit_naturality η_cof (homMk e_u)
        simp only [natTransComponent_natTransHom] at hnat ⊢
        exact hnat
      have heR_po : IsPushoutSquare (uncurry (SSet.yonedaEquiv.symm eR_out.edge)) := by
        change IsPushoutSquare (uncurry (SSet.yonedaEquiv.symm
          (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 3) ≫ TR))))
        rw [Equiv.symm_apply_apply, hTR_face 1 _ rfl, uncurry_curry]
        exact (isPushoutSquare_braiding_iff _).mpr hPR_out
      exact isIso_cofiber_transpose_of_isPushoutSquare hD.1 hs hG hG₀ hη_cof _ heR_eq heR_po
    have : IsIso (natTransWhiskerRight (cofiberFunctor s) rfl rfl (natTransHom H_GiR ≫ natTransHom H_uR)) := by
      rw [natTransWhiskerRight_comp (cofiberFunctor s) rfl rfl rfl]
      have : IsIso (natTransWhiskerRight (cofiberFunctor s) rfl rfl (natTransHom H_GiR)) := by
        rw [isIso_iff_isIso_natTransComponent]
        intro v; rw [natTransComponent_whiskerRight]
        have : IsIso (natTransComponent (natTransHom H_GiR) v) :=
          (isIso_iff_isIso_natTransComponent _).mp hGiR_iso v
        exact Functor.map_isIso _ _
      infer_instance
    infer_instance
  rw [curry_uncurry, ← hptR_cof, areHomotopic_iff_nonempty_iso]
  exact ⟨(asIso β_map).symm⟩

/-- Higher Algebra, Lemma 1.4.2.19 (p. 146). Let `C` be a quasicategory admitting finite colimits
and a final object, let `D` be a stable quasicategory, and let `f : C ⟶ C∗` be left adjoint to
forgetting the basepoint. Then restriction along `f` restricts to a categorical equivalence from
reduced excisive functors `Exc∗(C∗, D)` to right exact functors `Fun^{rex}(C, D)`. -/
theorem isCategoricalEquivalence_excisionAlongFreePointing
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hfin : AdmitsFiniteColimits C) (hC_final : ∃ t, IsFinal C t) (hD : IsStable D)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (hf : IsQuasicategoryLeftAdjoint f (pointedObjectsTarget C)) :
    let E := reducedExcisiveFunctors (pointedObjects C) D
    let R := fullSubcategory ((ihom C).obj D) fun x =>
      IsRightExact ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x))
    ∃ φ : (E : SSet.{u}) ⟶ (R : SSet.{u}),
      φ ≫ R.ι = E.ι ≫ (pre f).app D ∧ SimplicialMap.IsCategoricalEquivalence φ := by
  intro E R
  let P : SSet.{u} := (pointedObjects C : SSet.{u})
  let T : P ⟶ C := pointedObjectsTarget C
  have : P.Quasicategory := inferInstance
  have hP_pt : IsPointed P := exists_isZeroObject_pointedObjects hC_final
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  have : ((ihom P).obj D).Quasicategory := functorSimplicialSet_quasicategory P D
  have : (E : SSet.{u}).Quasicategory := quasicategory_reducedExcisiveFunctors P D
  have : (R : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  -- Step 1: Forward map `φ : E ⟶ R`.
  have hφ_range : Subcomplex.range (E.ι ≫ (pre f).app D) ≤ R := by
    refine range_le_fullSubcategory_of_vertices _ _ fun x => ?_
    let F : P ⟶ D := (functionSpaceVertexEquiv P D).symm x.val
    have hF_exc : IsExcisive F := (mem_fullSubcategory_obj_zero _ _).mp x.property.1
    have hF_red : IsReduced F := (mem_fullSubcategory_obj_zero _ _).mp x.property.2
    have hpre : (functionSpaceVertexEquiv C D).symm (((pre f).app D).app (op ⦋0⦌) x.val) = f ≫ F := by
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv P D) x.val,
        functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    change IsRightExact ((functionSpaceVertexEquiv C D).symm (((pre f).app D).app (op ⦋0⦌) x.val))
    rw [hpre, isRightExact_iff_isExcisive_and_initial_to_final hfin hD]
    refine ⟨fun σ hσ => ?_, fun i hi => ?_⟩
    · have hpo : IsPushoutSquare (σ ≫ f) := by
        unfold IsPushoutSquare at hσ ⊢
        simpa only [Category.assoc] using hf.isColimitDiagram_comp _ hσ
      simpa only [Category.assoc] using hF_exc (σ ≫ f) hpo
    · have hinit : IsInitial P (f.app (op ⦋0⦌) i) := by
        rw [isInitial_iff_isColimitDiagram_empty] at hi ⊢
        simpa only [Category.assoc, SSet.const_comp] using hf.isColimitDiagram_comp _ hi
      exact hF_red _ (isZero_of_isInitial hP_pt hinit).2
  let φ : (E : SSet.{u}) ⟶ (R : SSet.{u}) := Subcomplex.lift (E.ι ≫ (pre f).app D) hφ_range
  have hφ : φ ≫ R.ι = E.ι ≫ (pre f).app D := Subcomplex.lift_ι _ _
  -- Step 2: Backward map `ψ : R ⟶ E` via `cofiberReduction`.
  obtain ⟨s, hs⟩ := exists_cofiberSection hD
  have hR_le_exc : R ≤ excisiveFunctors C D := by
    dsimp only [R]
    rw [← excisiveFunctors_inf_initialToFinal_eq_rightExact hfin hD]
    exact inf_le_left
  let incR : (R : SSet.{u}) ⟶ (excisiveFunctors C D : SSet.{u}) :=
    Subcomplex.homOfLE hR_le_exc
  let ψ : (R : SSet.{u}) ⟶ (E : SSet.{u}) :=
    incR ≫ cofiberReduction C (isStable_iff_isStableQuasicategory.mp hD) s hs
  have hψ : ψ ≫ E.ι = R.ι ≫ cofiberOnPointedObjects C s := by
    dsimp only [ψ, incR]
    rw [Category.assoc, cofiberReduction_ι, Subcomplex.homOfLE_ι_assoc]
  -- Obtain adjunction units for `f ⊣ T` and `cofiberFunctor s ⊣ G`.
  obtain ⟨η_f, hη_f⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f T).mp hf
  obtain ⟨rG, hrG⟩ := exists_section_of_trivialKanFibrations (trivialKanFibrations_arrowsFromZero hD.1)
  let G : D ⟶ (ihom (Δ[1] : SSet.{u})).obj D := rG ≫ (arrowsFromZero D).ι
  have hG : G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = 𝟙 D := by
    dsimp only [G]; rw [Category.assoc, hrG]
  have hG₀ (x : D _⦋0⦌) : IsPointwiseLeftKan targetVertex
      ((functionSpaceVertexEquiv _ D).symm (G.app (op ⦋0⦌) x)) :=
    (mem_fullSubcategory_obj_zero _ _).mp (rG.app (op ⦋0⦌) x).2
  obtain ⟨η_cof, hη_cof⟩ := exists_isCofiberUnit hD.1 hs hG hG₀
  have hη_cof_unit : η_cof.IsUnit := hη_cof.isUnit hD.1 hs hG hG₀
  -- Step 3: Prove `AreHomotopic (φ ≫ ψ) (𝟙 E)`.
  have hφψ : AreHomotopic (φ ≫ ψ) (𝟙 (E : SSet.{u})) := by
    have hE_full : ∃ Q_E, E = fullSubcategory ((ihom P).obj D) Q_E :=
      ⟨fun x => let F := (functionSpaceVertexEquiv P D).symm (HomotopyCategory.objEquiv x)
          IsExcisive F ∧ IsReduced F, by ext n σ; exact forall_and.symm⟩
    refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι hE_full ?_
    rw [Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc, Category.id_comp]
    exact areHomotopic_pre_cofiberOnPointedObjects hfin hC_final hD η_f hη_f s hs G hG hG₀
      η_cof hη_cof hη_cof_unit
  -- Step 4: Prove `AreHomotopic (ψ ≫ φ) (𝟙 R)`.
  have hψφ : AreHomotopic (ψ ≫ φ) (𝟙 (R : SSet.{u})) := by
    have hR_full : ∃ Q_R, R = fullSubcategory ((ihom C).obj D) Q_R := ⟨_, rfl⟩
    refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι hR_full ?_
    rw [Category.assoc, hφ, ← Category.assoc, hψ, Category.assoc, Category.id_comp]
    exact areHomotopic_cofiberOnPointedObjects_pre hfin hD η_f hη_f s hs rG hrG η_cof hη_cof hη_cof_unit
  -- Step 5: Conclude `φ` is a categorical equivalence with homotopy inverse `ψ`.
  refine ⟨φ, hφ, (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences φ).mpr
    ((SSet.categoricalEquivalences_iff_exists_inverse φ).mpr
      ⟨ψ, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hφψ,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hψφ⟩)⟩

/-! ### Higher Algebra, Proposition 1.4.2.21 -/

private theorem areHomotopic_evalAtVertex_of_iso {K D : SSet.{u}} [K.Quasicategory] [D.Quasicategory]
    {x y : K _⦋0⦌} (e : mk x ≅ mk y) :
    AreHomotopic (evalAtVertex x D) (evalAtVertex y D) := by
  obtain ⟨k, hk₀, hk₁⟩ := LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices e
  let : SSet.coherentIso.{u}.KanComplex :=
    HigherToposTheory.coherentIso_kanComplex
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    HigherToposTheory.coherentIso_isWeaklyContractible
    HigherToposTheory.coherentIso_x₀_ne_x₁ _ _).mpr ?_
  let H : ((ihom K).obj D) ⊗ SSet.coherentIso.{u} ⟶ D :=
    ((β_ ((ihom K).obj D) SSet.coherentIso.{u}).hom) ≫
      (k ▷ ((ihom K).obj D)) ≫ uncurry (𝟙 ((ihom K).obj D))
  refine ⟨H, ?_, ?_⟩
  · dsimp only [H]
    rw [← Category.assoc, ← Category.assoc]
    have h1 : lift (𝟙 ((ihom K).obj D)) (SSet.const SSet.coherentIso.x₀) ≫
        (β_ ((ihom K).obj D) SSet.coherentIso.{u}).hom ≫ (k ▷ ((ihom K).obj D)) =
        lift (SSet.const x) (𝟙 ((ihom K).obj D)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp, hk₀]
      · simp
    rw [Category.assoc (lift _ _), h1, ← comp_evalAtVertex, Category.id_comp]
  · dsimp only [H]
    rw [← Category.assoc, ← Category.assoc]
    have h1 : lift (𝟙 ((ihom K).obj D)) (SSet.const SSet.coherentIso.x₁) ≫
        (β_ ((ihom K).obj D) SSet.coherentIso.{u}).hom ≫ (k ▷ ((ihom K).obj D)) =
        lift (SSet.const y) (𝟙 ((ihom K).obj D)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp, hk₁]
      · simp
    rw [Category.assoc (lift _ _), h1, ← comp_evalAtVertex, Category.id_comp]

/-- Higher Algebra, Proposition 1.4.2.21 (p. 147). If `D` is a stable quasicategory, then
evaluation at any pointed zero-sphere `Ω∞ : Sp(D) ⟶ D` is a categorical equivalence. -/
theorem isCategoricalEquivalence_omegaInfinity_of_isStable
    (D : SSet.{u + 1}) [D.Quasicategory] (hD : IsStable D)
    (s : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    SimplicialMap.IsCategoricalEquivalence (omegaInfinity D s) := by
  let S : SSet.{u + 1} := finiteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let : (pointedFiniteSpaces.{u} : SSet.{u + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  let pt : S _⦋0⦌ :=
    (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨ht_fin, c, hc_colim, ⟨hiso_s⟩⟩ := s.property
  obtain ⟨f, hf⟩ := exists_leftAdjoint_pointedObjectsTarget ⟨pt, ht_fin⟩
    admitsFiniteColimits_finiteSpaces
  -- Lemma 1.4.2.19: restriction along `f` gives a categorical equivalence `Sp(D) ⟶ Fun^{rex}(S, D)`.
  obtain ⟨φ, hφ_eq, hφ_eqv⟩ :=
    isCategoricalEquivalence_excisionAlongFreePointing admitsFiniteColimits_finiteSpaces
      ⟨pt, ht_fin⟩ hD hf
  -- Remark 1.4.2.6: evaluation at `pt` gives a categorical equivalence `Fun^{rex}(S, D) ⟶ D`.
  have hev_eqv := isCategoricalEquivalence_evalAtVertex_rightExact_finiteSpaces D hD.admitsFiniteColimits
  have hcomp_eqv : SimplicialMap.IsCategoricalEquivalence
      ((spectrumObjects D).ι ≫ evalAtVertex (f.app (op ⦋0⦌) pt) D) := by
    have hcomp : φ ≫ (fullSubcategory ((ihom S).obj D) fun x =>
        IsRightExact ((functionSpaceVertexEquiv S D).symm (HomotopyCategory.objEquiv x))).ι ≫
        evalAtVertex pt D =
        (spectrumObjects D).ι ≫ evalAtVertex (f.app (op ⦋0⦌) pt) D := by
      rw [← Category.assoc, hφ_eq, Category.assoc, pre_app_comp_evalAtVertex]
      rfl
    rw [← hcomp]
    exact hφ_eqv.comp hev_eqv
  -- Compare `f(pt)` with `s.val` in `pointedFiniteSpaces.{u}` using `nonempty_iso_leftAdjoint_coproductPointing`.
  have hq_eq : (Sigma.desc (f := fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1}))
        fun _ : ULift.{u + 1} Bool => SSet.const pt) =
      (Sigma.desc (f := fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1}))
        fun i : ULift.{u + 1} Bool =>
          SSet.const (if i.down = true then pt else pt)) :=
    Sigma.hom_ext (f := fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) _ _ fun ⟨b⟩ => by
      cases b <;> simp
  have hcolim_cast : ∀ {q : (∐ fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) ⟶ S}
      (hq : (Sigma.desc (f := fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1}))
        fun _ : ULift.{u + 1} Bool => SSet.const pt) = q),
      IsInfinityColimit q (hq ▸ c) := by
    rintro _ rfl; exact hc_colim
  have hc_colim' := hcolim_cast hq_eq
  obtain ⟨hiso_f⟩ := nonempty_iso_leftAdjoint_coproductPointing ht_fin hf pt (hq_eq ▸ c) hc_colim'
  have hiso_cast : ∀ {q : (∐ fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) ⟶ S}
      (hq : (Sigma.desc (f := fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1}))
        fun _ : ULift.{u + 1} Bool => SSet.const pt) = q)
      (hiso : mk (f.app (op ⦋0⦌) pt) ≅ mk ((simplicialUndercategoryChange
        (r := SSet.const pt) q
        (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) ⟨true⟩)
        (𝟙 S) (by rw [← hq, Category.comp_id, Sigma.ι_comp_desc]) ≫
        finalUndercategoryToPointed ht_fin).app (op ⦋0⦌) (hq ▸ c))),
      mk (f.app (op ⦋0⦌) pt) ≅ mk ((simplicialUndercategoryChange
        (r := SSet.const pt) (Sigma.desc (f := fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1}))
          fun _ : ULift.{u + 1} Bool => SSet.const pt)
        (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) ⟨true⟩)
        (𝟙 S) (by rw [Category.comp_id, Sigma.ι_comp_desc]) ≫
        finalUndercategoryToPointed ht_fin).app (op ⦋0⦌) c) := by
    rintro _ rfl hiso; exact hiso
  have hiso_fs : mk (f.app (op ⦋0⦌) pt) ≅ mk s.val :=
    hiso_cast hq_eq hiso_f ≪≫ hiso_s.symm
  have hhom : AreHomotopic
      ((spectrumObjects D).ι ≫ evalAtVertex (f.app (op ⦋0⦌) pt) D)
      (omegaInfinity D s) :=
    (areHomotopic_evalAtVertex_of_iso (D := D) hiso_fs).comp_left (spectrumObjects D).ι
  exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    ((categoricalEquivalences_iff_of_areHomotopic hhom).mp hcomp_eqv.categoricalEquivalences)

end HigherAlgebra.Spectra
