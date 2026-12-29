module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# Natural transformations as maps from a cylinder

A natural transformation between functors `K ⟶ C` is a map `K × Δ¹ ⟶ C`. If all its components are
equivalences, then the two functors are homotopic.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherToposTheory
open SSet (Edge Subcomplex)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {C : SSet.{u}}

/-- Whether a map in the homotopy category is an isomorphism depends only on the underlying
1-simplex of the edge. -/
theorem isIso_homMk_iff_of_edge_eq {a b a' b' : C _⦋0⦌} {e : Edge a b} {e' : Edge a' b'}
    (h : e.edge = e'.edge) : IsIso (homMk e) ↔ IsIso (homMk e') := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg (C.δ 1) h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans e'.tgt_eq)
  rw [Edge.ext h]

/-- An edge is an equivalence exactly when it gives an isomorphism in the homotopy category. -/
theorem isEquivalenceEdge_yonedaEquiv_symm_iff {a b : C _⦋0⦌} (e : Edge a b) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) ↔ IsIso (homMk e) :=
  isIso_homMk_iff_of_edge_eq (Equiv.apply_symm_apply _ _)

/-- A natural transformation between functors with values in a full subcategory lies in this full
subcategory. -/
theorem exists_cylinder_fullSubcategory {R : ObjectProperty C.HomotopyCategory} {K : SSet.{u}}
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) {f g : K ⟶ (fullSubcategory C R : SSet.{u})}
    (h₀ : SSet.ι₀ ≫ H = f ≫ (fullSubcategory C R).ι)
    (h₁ : SSet.ι₁ ≫ H = g ≫ (fullSubcategory C R).ι) :
    ∃ U : K ⊗ (Δ[1] : SSet.{u}) ⟶ (fullSubcategory C R : SSet.{u}),
      U ≫ (fullSubcategory C R).ι = H ∧ SSet.ι₀ ≫ U = f ∧ SSet.ι₁ ≫ U = g := by
  have hr : Subcomplex.range H ≤ fullSubcategory C R := by
    refine range_le_fullSubcategory_of_vertices _ _ ?_
    rintro ⟨x, a⟩
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases a
    · have h := ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) x
      have h₂ : H.app _ (x, SSet.stdSimplex.obj₀Equiv.symm 0) = (f.app _ x).1 := by
        refine Eq.trans ?_ h
        exact congrArg (H.app _) (Prod.ext (by simp; rfl) (by simp; rfl))
      exact (congrArg (fun z ↦ R (mk z)) h₂).mpr
        ((mem_fullSubcategory_obj_zero _ _).1 (f.app _ x).2)
    · have h := ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) x
      have h₂ : H.app _ (x, SSet.stdSimplex.obj₀Equiv.symm 1) = (g.app _ x).1 := by
        refine Eq.trans ?_ h
        exact congrArg (H.app _) (Prod.ext (by simp; rfl) (by simp; rfl))
      exact (congrArg (fun z ↦ R (mk z)) h₂).mpr
        ((mem_fullSubcategory_obj_zero _ _).1 (g.app _ x).2)
  have e : Subcomplex.lift H hr ≫ (fullSubcategory C R).ι = H := Subcomplex.lift_ι H hr
  exact ⟨Subcomplex.lift H hr, e,
    by rw [← cancel_mono (fullSubcategory C R).ι, Category.assoc, e, h₀],
    by rw [← cancel_mono (fullSubcategory C R).ι, Category.assoc, e, h₁]⟩

variable [C.Quasicategory]

/-- A natural transformation whose components are equivalences gives homotopic functors. -/
theorem areHomotopic_of_isEquivalenceEdge {K : SSet.{u}} (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (h : ∀ x : K _⦋0⦌, IsEquivalenceEdge (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H)) :
    AreHomotopic (SSet.ι₀ ≫ H) (SSet.ι₁ ≫ H) := by
  let η : SSet.Homotopy (SSet.ι₀ ≫ H) (SSet.ι₁ ≫ H) :=
    { h := H
      h₀ := rfl
      h₁ := rfl
      rel := ((SSet.Subcomplex.isInitialBot (X := K)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  refine SliceClassification.areHomotopic_of_homotopy η fun x ↦ (isIso_homMk_iff_of_edge_eq ?_).1
    (h x)
  exact SSet.yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans
    (SliceClassification.homEdge_yoneda η x).symm)

end HigherAlgebra.Quasicategories
