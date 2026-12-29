module

public import HigherAlgebra.Stable.LeftCompletionFunctor
public import HigherAlgebra.Stable.TExact
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Functors between left completions

Let `F : C ⟶ D` be a t-exact functor of stable quasicategories with t-structures. Composition with
`F` sends towers to towers, because `F` preserves the truncations. So it gives a functor `F'` from
the left completion of `C` to that of `D`, which is the only one with
`F' ≫ ι = ι ≫ (ihom ℤ).map F`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.SliceClassification (areHomotopic_of_comp_fullSubcategory_ι homEdge_yoneda
  homotopyPrecomp homotopyPostcomp homEdge_homotopyPrecomp)
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} {P Q : ObjectProperty C.HomotopyCategory}
  {P' Q' : ObjectProperty D.HomotopyCategory}

/-- Composition with `F` sends a diagram `x` to the composite of `x` and `F`. -/
theorem functionSpaceVertexEquiv_symm_ihom_map {K : SSet.{u}} (F : C ⟶ D)
    (x : ((ihom K).obj C) _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv K D).symm (((ihom K).map F).app (op ⦋0⦌) x) =
      (SSet.functionSpaceVertexEquiv K C).symm x ≫ F := by
  have h := LocalEquivalences.functionSpaceVertexEquiv_symm_app (𝟙 ((ihom K).obj C) ≫
    (ihom K).map F) x
  rw [uncurry_natural_right, ← Category.assoc,
    ← LocalEquivalences.functionSpaceVertexEquiv_symm_app] at h
  exact h

variable [C.Quasicategory] [D.Quasicategory]

/-- Composition with a t-exact functor sends towers to towers. -/
theorem IsTExact.isTower {F : C ⟶ D} (hF : IsTExact P Q P' Q' F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q') {G : intNerve.{u} ⟶ C}
    (hG : IsTower Q G) : IsTower Q' (G ≫ F) :=
  ⟨fun n ↦ hF.shift_right hC hD h'.2.1 (hG.1 n),
    fun m n hmn ↦ hF.isLocalizationMorphism hC hD h h' (hG.2 m n hmn)⟩

/-- A t-exact functor induces a functor between the left completions. -/
theorem IsTExact.exists_leftCompletion {F : C ⟶ D} (hF : IsTExact P Q P' Q' F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q') :
    ∃ F' : (leftCompletion Q : SSet.{u}) ⟶ leftCompletion Q',
      F' ≫ (leftCompletion Q').ι = (leftCompletion Q).ι ≫ (ihom intNerve).map F := by
  refine ⟨SSet.Subcomplex.lift ((leftCompletion Q).ι ≫ (ihom intNerve).map F)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_), SSet.Subcomplex.lift_ι _ _⟩
  exact (congrArg (IsTower Q') (functionSpaceVertexEquiv_symm_ihom_map F x.1)).mpr
    (hF.isTower hC hD h h' ((mem_fullSubcategory_obj_zero _ _).1 x.2))

section Values

variable {F : C ⟶ D} {F' : (leftCompletion Q : SSet.{u}) ⟶ leftCompletion Q'}
  (hF' : F' ≫ (leftCompletion Q').ι = (leftCompletion Q).ι ≫ (ihom intNerve).map F)
include hF'

omit [C.Quasicategory] [D.Quasicategory]

/-- The functor `F'` induced by `F` sends a tower `x` to the tower `n ↦ F (x n)`. -/
theorem towerValue_of_comp_ι_eq (x : (leftCompletion Q : SSet.{u}) _⦋0⦌) (n : ℤ) :
    towerValue (F'.app (op ⦋0⦌) x).1 n = F.app (op ⦋0⦌) (towerValue x.1 n) := by
  have h : (F'.app (op ⦋0⦌) x).1 = ((ihom intNerve).map F).app (op ⦋0⦌) x.1 := by
    have := ConcreteCategory.congr_hom (congr_app hF' (op ⦋0⦌)) x
    exact this
  rw [towerValue, h, functionSpaceVertexEquiv_symm_ihom_map]
  rfl

/-- The functor induced by `F` detects the class of the towers with values in `R`, for the preimage
of `R` under `F`. -/
theorem leftCompletionClass_inverseImage_iff (R : ObjectProperty D.HomotopyCategory)
    (X : (leftCompletion Q : SSet.{u}).HomotopyCategory) :
    leftCompletionClass Q (R.inverseImage (SSet.mapHomotopyCategory F)) X ↔
      leftCompletionClass Q' R ((SSet.mapHomotopyCategory F').obj X) := by
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  refine leftCompletionClass_iff.trans (Iff.trans (forall_congr' fun n ↦ ?_)
    (leftCompletionClass_iff (x := F'.app (op ⦋0⦌) x)).symm)
  rw [towerValue_of_comp_ι_eq hF']
  exact Iff.rfl

end Values

/-- Let `θ` be a canonical functor from `D` to its left completion and let `V : K ⟶ D` be a functor.
If the maps from `V x` to the values `W x n` of a functor `W` to the left completion form a natural
transformation whose components are localizations with respect to `D≤-n`, then `W` is equivalent to
`V ≫ θ`. -/
theorem IsLeftCompletionFunctor.areHomotopic_comp {K : SSet.{u}} [K.Quasicategory]
    (hD : IsStable D) (h' : IsTStructure P' Q') {θ : D ⟶ leftCompletion Q'}
    (hθ : IsLeftCompletionFunctor Q' θ) {V : K ⟶ D} {W : K ⟶ leftCompletion Q'}
    (η : SSet.Homotopy (snd intNerve K ≫ V) (uncurry (W ≫ (leftCompletion Q').ι)))
    (hη : ∀ (n : ℤ) (x : K _⦋0⦌), IsLocalizationMorphism (shift Q' (-n))
      (lift (SSet.const (intVertex n, x)) (𝟙 Δ[1]) ≫ η.h)) : AreHomotopic W (V ≫ θ) := by
  obtain ⟨κ, hκ⟩ := hθ
  have := h'.areHomotopic_of_isLocalizationMorphism hD η (homotopyPrecomp (intNerve ◁ V) κ) hη
    fun n x ↦ by
      let y : (intNerve.{u} ⊗ K : SSet.{u}) _⦋0⦌ := (intVertex n, x)
      have e := (homEdge_yoneda (homotopyPrecomp (intNerve ◁ V) κ) y).symm.trans
        ((congrArg (fun e ↦ SSet.yonedaEquiv.symm (SSet.Edge.edge e))
          (homEdge_homotopyPrecomp (intNerve ◁ V) κ y)).trans (homEdge_yoneda κ _))
      exact (congrArg (IsLocalizationMorphism _) e).mpr (hκ n (V.app (op ⦋0⦌) x))
  rw [← uncurry_natural_left, ← Category.assoc] at this
  refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
  rwa [← areHomotopic_curry_iff, curry_uncurry, curry_uncurry] at this

/-- The canonical functors to the left completions commute with a t-exact functor and with the
functor that it induces, up to equivalence. -/
theorem IsTExact.areHomotopic_leftCompletion {F : C ⟶ D} (hF : IsTExact P Q P' Q' F)
    (hC : IsStable C) (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ)
    {θ' : D ⟶ leftCompletion Q'} (hθ' : IsLeftCompletionFunctor Q' θ')
    {F' : (leftCompletion Q : SSet.{u}) ⟶ leftCompletion Q'}
    (hF' : F' ≫ (leftCompletion Q').ι = (leftCompletion Q).ι ≫ (ihom intNerve).map F) :
    AreHomotopic (θ ≫ F') (F ≫ θ') := by
  obtain ⟨η, hη⟩ := hθ
  obtain ⟨η', hη'⟩ : ∃ η' : SSet.Homotopy (snd intNerve C ≫ F)
      (uncurry ((θ ≫ F') ≫ (leftCompletion Q').ι)), η'.h = η.h ≫ F := by
    rw [Category.assoc, hF', ← Category.assoc, uncurry_natural_right]
    exact ⟨homotopyPostcomp F η, rfl⟩
  refine hθ'.areHomotopic_comp hD h' η' fun n x ↦ ?_
  rw [hη']
  exact hF.isLocalizationMorphism hC hD h h' (hη n x)

end HigherAlgebra.Stable
