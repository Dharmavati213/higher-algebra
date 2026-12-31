module

public import HigherAlgebra.AdjointableDiagrams.CatInfinityStrictSquares
import HigherAlgebra.Presentable.CatInfinityPresentable
import HigherAlgebra.SimplicialCategory.StrictArrowsComparison
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
import HigherToposTheory.Chapter6.GeometricPresheafFactorization
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PresentableSubcategories
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import HigherAlgebra.Quasicategory.EquivalenceEdges

/-!
# Arrows in the category of ∞-categories

Every functor of ∞-categories is equivalent to a categorical fibration. We use this to show that the
coherent nerve of the simplicial category of categorical fibrations and strictly commutative squares
is equivalent to `Fun(Δ¹, Cat∞)`. For this we prove the conditions of
`FibrantArrow.categoricalEquivalences_toArrows` for the simplicial category of small ∞-categories.
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory
open LeanFormalizations.Quasicategories Opposite SSet
open HigherAlgebra.CoherentNerve (arrow)
open HigherToposTheory.catInfinity (homInclusion homPointEquiv homVertexEquiv)
open MonoidalClosed (curry uncurry)
open SSet.HomotopyCategory (homMk)
open HigherAlgebra.Presentable HigherAlgebra.SimplicialCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.AdjointableDiagrams

private theorem exists_factorization {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) : ∃ (E : SSet.{u}) (_ : E.Quasicategory) (j : C ⟶ E) (q : E ⟶ D),
      j ≫ q = f ∧ categoricalEquivalences j ∧ categoricalFibrations q := by
  let d := MorphismProperty.factorizationData quasicategoryIsofibrations.llp
    quasicategoryIsofibrations f
  have hq := (categoricalFibrations_iff_quasicategoryIsofibrations d.p).2 d.hp
  have : InnerFibration d.p :=
    ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges d.p).1 hq).1
  exact ⟨d.Z, quasicategory_of_innerFibration d.p, d.i, d.p, d.fac,
    (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ d.hi).2, hq⟩

/-- In a 2-simplex whose first edge is invertible, the other two edges are equivalent arrows. -/
private theorem areHomotopic_of_triangle {X : SSet.{u}} [X.Quasicategory] (τ : X _⦋2⦌)
    (h : IsIso (homMk (Edge.mk' (X.δ 2 τ)))) :
    AreHomotopic (SSet.yonedaEquiv.symm (X.δ 1 τ)) (SSet.yonedaEquiv.symm (X.δ 0 τ)) := by
  have h₀₁ : X.δ 1 (X.δ 1 τ) = X.δ 1 (X.δ 2 τ) := (SSet.δ_comp_δ_apply (i := 1) (j := 1)
    le_rfl τ).symm
  have h₁₂ : X.δ 1 (X.δ 0 τ) = X.δ 0 (X.δ 2 τ) := (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide)
    τ).symm
  have h₀₂ : X.δ 0 (X.δ 1 τ) = X.δ 0 (X.δ 0 τ) := SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl τ
  let e₀₂ : Edge (X.δ 1 (X.δ 2 τ)) (X.δ 0 (X.δ 0 τ)) := Edge.mk (X.δ 1 τ) h₀₁ h₀₂
  let e₁₂ : Edge (X.δ 0 (X.δ 2 τ)) (X.δ 0 (X.δ 0 τ)) := Edge.mk (X.δ 0 τ) h₁₂ rfl
  have H := HomotopyCategory.homMk_comp_homMk (e₀₂ := e₀₂)
    (Edge.CompStruct.mk (e₀₁ := Edge.mk' (X.δ 2 τ)) (e₁₂ := e₁₂) τ rfl rfl rfl)
  exact areHomotopic_of_commSq (f := e₀₂) (g := e₁₂) (asIso (homMk (Edge.mk' (X.δ 2 τ))))
    (Iso.refl _) ((Category.comp_id _).trans H.symm)

section Empty

/-- The empty ∞-category. -/
private def emptyQuasicategory : SmallQuasicategory.{u} :=
  ⟨nerve (Discrete PEmpty.{u + 1}), inferInstance⟩

private instance (n : SimplexCategoryᵒᵖ) : IsEmpty (emptyQuasicategory.{u}.1.obj n) :=
  ⟨fun x ↦ (x.obj 0).as.elim⟩

private theorem categoricalFibrations_empty {D : SmallQuasicategory.{u}}
    (f : emptyQuasicategory.{u}.1 ⟶ D.1) : categoricalFibrations f := by
  have := D.2
  have := emptyQuasicategory.{u}.2
  refine (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
    ((Quasicategory.isCategoricalFibration_iff_exists_edge _).2
      ⟨⟨fun P Q j h ↦ ?_⟩, fun x ↦ isEmptyElim x⟩)
  rw [innerHornInclusions_eq_iSup] at h
  simp only [MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i, h0, hn⟩⟩ := h
  refine ⟨fun {f g} sq ↦ ?_⟩
  exact isEmptyElim (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [horn_obj_zero]; trivial⟩)

private theorem fibration_empty {X Y : ForgetEnrichment SSet.{u + 1} catInfinitySimplicial.{u}}
    (i : (ForgetEnrichment.of SSet.{u + 1} (quasicategoryObj emptyQuasicategory.{u})) ⟶ Y) :
    Fibration (eHomWhiskerLeft SSet.{u + 1} X i) := by
  obtain ⟨f, rfl⟩ := functorHom_surjective (C := emptyQuasicategory.{u}) (D := Y) i
  exact fibration_eHomWhiskerLeft_functorHom X f (categoricalFibrations_empty f)

private theorem isTerminal_empty (X : ForgetEnrichment SSet.{u + 1} catInfinitySimplicial.{u}) :
    Nonempty (IsTerminal
      ((ForgetEnrichment.of SSet.{u + 1} (quasicategoryObj emptyQuasicategory.{u})) ⟶[SSet.{u + 1}]
        X)) := by
  let E := emptyQuasicategory.{u}
  let Z : SmallQuasicategory.{u} := X
  let f : E.1 ⟶ Z.1 := ⟨fun n ↦ TypeCat.ofHom fun x ↦ isEmptyElim x, fun _ _ _ ↦ by
    ext x; exact isEmptyElim x⟩
  refine ⟨IsTerminal.ofUniqueHom (fun Y ↦ CartesianMonoidalCategory.toUnit Y ≫ homPointEquiv E Z f)
    fun Y m ↦ ?_⟩
  refine (cancel_mono (homInclusion E Z)).1 (MonoidalClosed.uncurry_injective ?_)
  ext n x
  exact isEmptyElim (α := E.1.obj n) x.1.down

end Empty

/-- Every arrow of `Cat∞` is equivalent to an arrow that is given by a categorical fibration. -/
private theorem exists_fibrantArrow {C D : SmallQuasicategory.{u}} (φ : C.1 ⟶ D.1) :
    ∃ G : FibrantArrow catInfinitySimplicial.{u},
      AreHomotopic ((catInfinity.edgeEquiv C D).symm φ).val
        ((catInfinity.edgeEquiv G.src G.tgt).symm G.toFunctor).val := by
  have := C.2
  have := D.2
  obtain ⟨E, hE, j, q, rfl, hj, hq⟩ := exists_factorization φ
  let E' : SmallQuasicategory.{u} := ⟨E, hE⟩
  let G : FibrantArrow catInfinitySimplicial.{u} := fibrantArrow (C := E') (D := D) q hq
  have hG : G.toFunctor = q := G.toFunctor_eq rfl
  obtain ⟨σ, h₂, h₀, h₁⟩ := GeometricPresheafFactorization.exists_catInfinity_comparisonTriangle
    (A := C) (B := E') (C := D)
    j q (j ≫ q) (.refl _)
  have h (i : Fin 3) : SSet.yonedaEquiv.symm (catInfinity.{u}.δ i (SSet.yonedaEquiv σ)) =
      stdSimplex.δ i ≫ σ := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have h₃ := areHomotopic_of_triangle (SSet.yonedaEquiv σ) (by
    have h' : catInfinity.{u}.δ 2 (SSet.yonedaEquiv σ) = SSet.yonedaEquiv
        ((catInfinity.edgeEquiv C E').symm j).val :=
      ((Equiv.symm_apply_eq _).1 (h 2)).trans (congrArg _ h₂)
    rw [h']
    exact (isIso_homMk_catInfinity_iff_categoricalEquivalences (C := C) (D := E') j).2 hj)
  rw [h, h, h₀, h₁] at h₃
  exact ⟨G, hG ▸ h₃⟩

/-- The coherent nerve of the simplicial category of categorical fibrations and strictly commutative
squares is equivalent to the ∞-category of arrows of `Cat∞`. -/
theorem categoricalEquivalences_toArrows_catInfinity :
    categoricalEquivalences (FibrantArrow.toArrows catInfinitySimplicial.{u}) := by
  refine FibrantArrow.categoricalEquivalences_toArrows catInfinity.kanComplex_hom
    (fun i ↦ fibration_empty i) (fun X ↦ isTerminal_empty X) (fun d ↦ ?_) (fun F ↦ ?_)
  · have := GiraudDisjointness.small_horn20.{u, u + 1}
    exact isPresentableQuasicategory_catInfinity.2 d
  · obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective F
    obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
    obtain ⟨G, hG⟩ := exists_fibrantArrow (homVertexEquiv _ _ (arrow s 0 1 (by decide)))
    rw [← yonedaEquiv_symm_eq_edgeEquiv_symm, ← functionSpaceVertexEquiv_symm_toArrows] at hG
    obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hG
    rw [Equiv.apply_symm_apply] at e
    exact ⟨G, ⟨e.symm⟩⟩

end HigherAlgebra.AdjointableDiagrams
