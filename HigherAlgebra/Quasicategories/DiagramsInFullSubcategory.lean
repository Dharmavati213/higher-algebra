module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter5.LocalObjectLimits

/-!
# Diagrams with values in a full subcategory

Let `R` be a class of objects of a quasicategory `C`, and let `S` be a class of diagrams `K ⟶ C`
whose values are all in `R`. Then the full subcategory on `S` of the quasicategory of diagrams does
not change if we replace `C` by the full subcategory on `R`. The inclusion of this subcategory into
`C` induces an isomorphism.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {K C : SSet.{u}} [C.Quasicategory] {R : ObjectProperty C.HomotopyCategory}
  {S : ObjectProperty ((ihom K).obj C).HomotopyCategory}
  {S' : ObjectProperty ((ihom K).obj (fullSubcategory C R : SSet.{u})).HomotopyCategory}

/-- Suppose that all values of the diagrams in `S` are in `R`, and that `S'` is the class of
diagrams in the full subcategory on `R` that are in `S` as diagrams in `C`. Then the functor from
the full subcategory on `S'` to that on `S` is an isomorphism. -/
theorem isIso_diagrams_fullSubcategory
    (hS : ∀ x : ((ihom K).obj C) _⦋0⦌, S (mk x) → ∀ k : K _⦋0⦌,
      R (mk (((SSet.functionSpaceVertexEquiv K C).symm x).app (op ⦋0⦌) k)))
    (hS' : ∀ y : ((ihom K).obj (fullSubcategory C R : SSet.{u})) _⦋0⦌,
      S' (mk y) ↔ S (mk (((ihom K).map (fullSubcategory C R).ι).app (op ⦋0⦌) y)))
    {i : (fullSubcategory _ S' : SSet.{u}) ⟶ (fullSubcategory _ S : SSet.{u})}
    (hi : i ≫ (fullSubcategory _ S).ι =
      (fullSubcategory _ S').ι ≫ (ihom K).map (fullSubcategory C R).ι) : IsIso i := by
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (fullSubcategory C R : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom K).obj (fullSubcategory C R : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let T := fullSubcategory _ S
  -- The values of the diagrams in `S` are in `R`.
  obtain ⟨V, hV⟩ : ∃ V : K ⊗ (T : SSet.{u}) ⟶ (fullSubcategory C R : SSet.{u}),
      V ≫ (fullSubcategory C R).ι = uncurry T.ι := by
    refine ⟨SSet.Subcomplex.lift (uncurry T.ι) (range_le_fullSubcategory_of_vertices _ _ ?_),
      SSet.Subcomplex.lift_ι _ _⟩
    rintro ⟨k, x⟩
    have h := hS _ ((mem_fullSubcategory_obj_zero _ _).1 x.2) k
    have e : (SSet.functionSpaceVertexEquiv K C).symm x.1 = _ :=
      LocalEquivalences.functionSpaceVertexEquiv_symm_app T.ι x
    rw [e] at h
    have hc : (SSet.const x : K ⟶ T).app (op ⦋0⦌) k = x := by simp
    exact (congrArg (fun y ↦ R (mk ((uncurry T.ι).app (op ⦋0⦌) (k, y)))) hc).mp h
  have hV' : curry V ≫ (ihom K).map (fullSubcategory C R).ι = T.ι := by
    rw [← curry_natural_right, hV, curry_uncurry]
  obtain ⟨j, hj⟩ : ∃ j : (T : SSet.{u}) ⟶ (fullSubcategory _ S' : SSet.{u}),
      j ≫ (fullSubcategory _ S').ι = curry V := by
    refine ⟨SSet.Subcomplex.lift (curry V) (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (hS' _).2 ?_), SSet.Subcomplex.lift_ι _ _⟩
    have e := ConcreteCategory.congr_hom (congr_app hV' (op ⦋0⦌)) x
    exact (congrArg (fun y ↦ S (mk y)) e).mpr ((mem_fullSubcategory_obj_zero _ _).1 x.2)
  have : Mono i := mono_of_mono_fac hi
  have hji : j ≫ i = 𝟙 _ := by
    rw [← cancel_mono T.ι, Category.assoc, hi, ← Category.assoc, hj, hV', Category.id_comp]
  exact ⟨j, by rw [← cancel_mono i, Category.assoc, hji, Category.comp_id, Category.id_comp], hji⟩

end HigherAlgebra.Quasicategories
