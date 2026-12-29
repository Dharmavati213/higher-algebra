module

public import HigherAlgebra.Limits.RestrictionAlongInclusion
public import HigherAlgebra.Nerve.DiagramArrows
import HigherAlgebra.Limits.ConeTransformations
import HigherToposTheory.Chapter5.AdjunctionUnitExchange
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
-- The full subcategory is compared with the nerve of `A`.
import all HigherAlgebra.Limits.KanExtensionHomotopies
-- The class `natTransHom` of a transformation is compared with its components.
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison

/-!
# Transformations out of a left Kan extension that are determined at one object

Let `F` and `G` be functors from the nerve of a category `D` to a quasicategory. Suppose that `F` is
a left Kan extension of its restriction to a full subcategory `A`. Suppose that `A` has an object
`a` such that every map in `A` to `a` is the identity of `a`, and that the values of `G` at the
other objects of `A` are final. Then a transformation from `F` to `G` is determined, up to homotopy,
by its component at `a`, and every map `F a ⟶ G a` in the homotopy category is the component of a
transformation.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (fst lift)
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherToposTheory.CompactGlobalSectionsMate
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherAlgebra.Limits

variable {A D : Type u} [SmallCategory A] [SmallCategory D] {C : SSet.{u}} [C.Quasicategory]
  {F G H : nerve D ⟶ C}

/-! ### Composition -/

/-- The composite of two natural transformations that come from transformations of diagrams comes
from a transformation of diagrams. -/
theorem exists_homotopyCategoryFunctorMap_comp (α : SSet.Homotopy F G) (β : SSet.Homotopy G H) :
    ∃ γ : SSet.Homotopy F H,
      homotopyCategoryFunctorMap γ =
        homotopyCategoryFunctorMap α ≫ homotopyCategoryFunctorMap β := by
  obtain ⟨γ, hγ⟩ := exists_homotopy_comp α β
  exact ⟨γ, NatTrans.ext (funext fun d ↦ (hγ (nerveEquiv.symm d)).symm)⟩

/-- The identity comes from a transformation of diagrams. -/
theorem exists_homotopyCategoryFunctorMap_id (F : nerve D ⟶ C) :
    ∃ γ : SSet.Homotopy F F, homotopyCategoryFunctorMap γ = 𝟙 _ := by
  let γ : SSet.Homotopy F F := homotopyOfMap (fst _ _ ≫ F) rfl rfl
  refine ⟨γ, NatTrans.ext (funext fun d ↦ ?_)⟩
  obtain ⟨e, he, he'⟩ := represents_const (F.app _ (nerveEquiv.symm d))
  refine Eq.trans (congrArg homMk (SSet.Edge.ext (SSet.yonedaEquiv.symm.injective ?_))) he'
  refine (homEdge_yoneda γ _).trans (Eq.trans ?_ he.symm)
  change lift _ _ ≫ fst _ _ ≫ F = _
  rw [CartesianMonoidalCategory.lift_fst_assoc]
  exact SSet.const_comp _ _

/-! ### Evaluation at one object -/

omit [C.Quasicategory] in
private theorem homMk_homEdge_eq {K : SSet.{u}} {F G : K ⟶ C} (α : SSet.Homotopy F G) (x : K _⦋0⦌)
    (h₀ : ∀ F : K ⟶ C, (mapHomotopyCategory (evalAtVertex x C)).obj (functorHomotopyObj F) =
      mk (F.app _ x)) :
    homMk (homEdge α x) = eqToHom (h₀ F).symm ≫
      (mapHomotopyCategory (evalAtVertex x C)).map (natTransHom α) ≫ eqToHom (h₀ G) := by
  refine (eqToHom_homMk_eqToHom ((natTransEdge α).map (evalAtVertex x C)) _ ?_ _ _).symm
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry α.h)) ≫ evalAtVertex x C = _
  rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]

private theorem eqToHom_comp_comp {E : Type*} [Category* E] {x y x' y' : E} (hx : x = x')
    (hy : y = y') (g : x' ⟶ y') :
    eqToHom hx.symm ≫ (eqToHom hx ≫ g ≫ eqToHom hy.symm) ≫ eqToHom hy = g := by
  subst hx hy
  simp

section

variable {F G : nerve A ⟶ C} {a : A} (ha : ∀ b, (b ⟶ a) → b = a) (ha' : Subsingleton (a ⟶ a))
  (hG : ∀ b, b ≠ a → IsFinal C (G.app _ (nerveVertex b)))

include ha ha' hG

private theorem exists_homotopy_homEdge_eq (g : mk (F.app _ (nerveVertex a)) ⟶
    mk (G.app _ (nerveVertex a))) :
    ∃ α : SSet.Homotopy F G, homMk (homEdge α (nerveVertex a)) = g := by
  have h₀ (F : nerve A ⟶ C) : (mapHomotopyCategory (evalAtVertex (nerveVertex a) C)).obj
      (functorHomotopyObj F) = mk (F.app _ (nerveVertex a)) :=
    congrArg mk (evalAtVertex_functionSpaceVertexEquiv F _)
  obtain ⟨φ, hφ⟩ := (bijective_mapHomotopyCategory_evalAtVertex_of_isFinal ha ha' F G hG).2
    (eqToHom (h₀ F) ≫ g ≫ eqToHom (h₀ G).symm)
  obtain ⟨α, rfl⟩ := exists_natTransHom_eq φ
  refine ⟨α, (homMk_homEdge_eq α _ h₀).trans ?_⟩
  rw [hφ]
  exact eqToHom_comp_comp (h₀ F) (h₀ G) g

private theorem natTransHom_eq {α α' : SSet.Homotopy F G}
    (h : homMk (homEdge α (nerveVertex a)) = homMk (homEdge α' (nerveVertex a))) :
    natTransHom α = natTransHom α' := by
  have h₀ (F : nerve A ⟶ C) : (mapHomotopyCategory (evalAtVertex (nerveVertex a) C)).obj
      (functorHomotopyObj F) = mk (F.app _ (nerveVertex a)) :=
    congrArg mk (evalAtVertex_functionSpaceVertexEquiv F _)
  rw [homMk_homEdge_eq _ _ h₀, homMk_homEdge_eq _ _ h₀, cancel_epi, cancel_mono] at h
  exact (bijective_mapHomotopyCategory_evalAtVertex_of_isFinal ha ha' F G hG).1 h

omit [C.Quasicategory] ha ha' hG in
private theorem nerveMap_app (j : A ⥤ D) (a : A) :
    (nerveMap j).app (op ⦋0⦌) (nerveVertex a) =
      nerveVertex (j.obj a) :=
  ComposableArrows.ext₀ rfl

end

variable {j : A ⥤ D} {P : ObjectProperty (nerve D).HomotopyCategory} (h : IsFullInclusion j P)
  (hF : IsPointwiseLeftKan P F) {a : A} (ha : ∀ b, (b ⟶ a) → b = a) (ha' : Subsingleton (a ⟶ a))
  (hG : ∀ b, b ≠ a → IsFinal C (G.app _ (nerveVertex (j.obj b))))

include h hF ha ha' hG

/-- Every map `F a ⟶ G a` in the homotopy category is the component of a transformation. -/
theorem exists_homotopy_app_eq
    (g : (homotopyCategoryFunctor F).obj (j.obj a) ⟶ (homotopyCategoryFunctor G).obj (j.obj a)) :
    ∃ α : SSet.Homotopy F G, (homotopyCategoryFunctorMap α).app (j.obj a) = g := by
  have key (y : (nerve D) _⦋0⦌) (hy : (nerveMap j).app _ (nerveVertex a) = y)
      (g : mk (F.app _ y) ⟶ mk (G.app _ y)) :
      ∃ α : SSet.Homotopy F G, homMk (homEdge α y) = g := by
    subst hy
    obtain ⟨α₀, rfl⟩ := exists_homotopy_homEdge_eq ha ha' (F := nerveMap j ≫ F)
      (G := nerveMap j ≫ G) (fun b hb ↦
        (congrArg (fun x ↦ G.app _ x) (nerveMap_app j b)) ▸ hG b hb) g
    obtain ⟨α, hα⟩ := h.exists_homotopy hF α₀
    refine ⟨α, (congrArg homMk (homEdge_homotopyPrecomp (nerveMap j) α _)).symm.trans ?_⟩
    exact homMk_homEdge_eq_of_natTransHom_eq (natTransHom_congr hα) _
  exact key _ (nerveMap_app j a) g

/-- Two transformations with the same component at `a` have the same components everywhere. -/
theorem homotopyCategoryFunctorMap_eq {α α' : SSet.Homotopy F G}
    (hα : (homotopyCategoryFunctorMap α).app (j.obj a) =
      (homotopyCategoryFunctorMap α').app (j.obj a)) :
    homotopyCategoryFunctorMap α = homotopyCategoryFunctorMap α' := by
  -- The restrictions to `A` have the same class.
  have h₁ : natTransHom (homotopyPrecomp (nerveMap j) α) =
      natTransHom (homotopyPrecomp (nerveMap j) α') := by
    refine natTransHom_eq ha ha' (fun b hb ↦ (congrArg (fun x ↦ G.app _ x) (nerveMap_app j b)) ▸
      hG b hb) ?_
    have key (y : (nerve D) _⦋0⦌) (hy : (nerveMap j).app _ (nerveVertex a) = y)
        (hy' : homMk (homEdge α y) = homMk (homEdge α' y)) :
        homMk (homEdge α ((nerveMap j).app _ (nerveVertex a))) =
          homMk (homEdge α' ((nerveMap j).app _ (nerveVertex a))) := by
      subst hy
      exact hy'
    rw [homEdge_homotopyPrecomp, homEdge_homotopyPrecomp]
    exact key _ (nerveMap_app j a) hα
  -- So the restrictions to the full subcategory have the same class.
  obtain ⟨e, he⟩ := h.exists_iso
  have h₂ : (fullSubcategory (nerve D) P).ι = e.inv ≫ nerveMap j :=
    ((Iso.inv_comp_eq e).2 he.symm).symm
  have h₃ (α : SSet.Homotopy F G) :
      natTransWhiskerLeft (fullSubcategory (nerve D) P).ι rfl rfl (natTransHom α) =
        natTransWhiskerLeft e.inv (by rw [h₂, Category.assoc]) (by rw [h₂, Category.assoc])
          (natTransHom (homotopyPrecomp (nerveMap j) α)) := by
    rw [natTransWhiskerLeft_natTransHom _ _ _ _ (homotopyPrecomp _ α) rfl]
    refine (natTransWhiskerLeft_natTransHom _ _ _ _ _ ?_).symm
    change (fullSubcategory (nerve D) P).ι ▷ Δ[1] ≫ α.h = e.inv ▷ Δ[1] ≫ nerveMap j ▷ Δ[1] ≫ α.h
    rw [h₂, comp_whiskerRight, Category.assoc]
  have h₄ := (h₃ α).trans ((congrArg _ h₁).trans (h₃ α').symm)
  rw [natTransWhiskerLeft, natTransWhiskerLeft, cancel_epi, cancel_mono] at h₄
  have h₅ : natTransHom α = natTransHom α' :=
    (bijective_mapHomotopyCategory_pre_of_isPointwiseLeftKan P F G hF).1
      h₄
  exact NatTrans.ext (funext fun d ↦ homMk_homEdge_eq_of_natTransHom_eq h₅ _)

/-- Suppose that `G` is a left Kan extension too, and that the values of `F` at the objects of `A`
other than `a` are final. If the component of a transformation at `a` is an isomorphism, then all
components are isomorphisms. -/
theorem isIso_homotopyCategoryFunctorMap (hG' : IsPointwiseLeftKan P G)
    (hF' : ∀ b, b ≠ a → IsFinal C (F.app _ (nerveVertex (j.obj b))))
    (α : SSet.Homotopy F G) (hα : IsIso ((homotopyCategoryFunctorMap α).app (j.obj a))) :
    IsIso (homotopyCategoryFunctorMap α) := by
  obtain ⟨β, hβ⟩ := exists_homotopy_app_eq h hG' ha ha' hF'
    (inv ((homotopyCategoryFunctorMap α).app (j.obj a)))
  obtain ⟨γ, hγ⟩ := exists_homotopyCategoryFunctorMap_comp α β
  obtain ⟨γ', hγ'⟩ := exists_homotopyCategoryFunctorMap_comp β α
  obtain ⟨ι, hι⟩ := exists_homotopyCategoryFunctorMap_id F
  obtain ⟨ι', hι'⟩ := exists_homotopyCategoryFunctorMap_id G
  refine ⟨homotopyCategoryFunctorMap β, ?_, ?_⟩
  · rw [← hγ, ← hι]
    exact homotopyCategoryFunctorMap_eq h hF ha ha' hF' (by simp [hγ, hι, hβ])
  · rw [← hγ', ← hι']
    exact homotopyCategoryFunctorMap_eq h hG' ha ha' hG (by simp [hγ', hι', hβ])

end HigherAlgebra.Limits
