module

public import HigherAlgebra.AdjointableDiagrams.CylinderEdges
import HigherAlgebra.AdjointableDiagrams.EdgeDeterminedSubcomplexes
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter2.JoyalNotRightProper
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# CoCartesian fibrations as a subcategory of the ∞-categories over the interval

The ∞-category of coCartesian fibrations over the interval is a subcategory of the ∞-category of
∞-categories over the interval. We show that the inclusion is a categorical fibration: an
equivalence over the interval preserves and reflects coCartesian fibrations and coCartesian edges.
-/

public section

open CategoryTheory EnrichedCategory HigherAlgebra.MarkedOver HigherAlgebra.SimplicialCategory
open HigherAlgebra.CoherentNerve HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.catInfinity (homVertexEquiv)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams.MarkedFibration

/-- An invertible edge of the ∞-category of ∞-categories over the interval is a categorical
equivalence. -/
theorem categoricalEquivalences_edgeMap
    {x y : (simplicialNerveFunctor.obj (simplicialCategory degenerateEdges.{u})) _⦋0⦌}
    (e : Edge x y) (he : IsIso (homMk e)) : categoricalEquivalences (edgeMap e.edge) := by
  let W := total _ const_mem_degenerateEdges.{u}
  let F := simplicialNerveFunctor.map W.functor
  let s := F.app _ e.edge
  let f := homVertexEquiv _ _ (arrow s 0 1 (by decide))
  have hf : SSet.yonedaEquiv ((catInfinity.edgeEquiv _ _).symm f).val = s :=
    SSet.yonedaEquiv.symm.injective
      ((Equiv.symm_apply_apply _ _).trans (yonedaEquiv_symm_eq_edgeEquiv_symm s).symm)
  have h₁ : IsIso (homMk (e.map F)) := by
    exact inferInstanceAs (IsIso ((SSet.mapHomotopyCategory F).map (homMk e)))
  have h₂ := (isIso_homMk_catInfinity_iff_categoricalEquivalences f).1
    ((EdgeClass.isEquivalenceEdge_edge_iff _).1
      (hf.symm ▸ (EdgeClass.isEquivalenceEdge_edge_iff (e.map F)).2 h₁))
  have h₃ := W.homVertexEquiv_map (Z := obj e.edge 0) (Z' := obj e.edge 1)
    (arrow e.edge 0 1 (by decide))
  have h₄ : f = edgeMap e.edge :=
    (Category.comp_id _).symm.trans (h₃.trans (Category.id_comp _))
  exact h₄ ▸ h₂

private theorem isCocartesianMap_of_categoricalEquivalences {X X' : SSet.{u}} [X.Quasicategory]
    [X'.Quasicategory] {p : X ⟶ Δ[1]} {p' : X' ⟶ Δ[1]} {m : X ⟶ X'} (hm : m ≫ p' = p)
    (h : categoricalEquivalences m) (hp : IsCocartesianFibration p) : IsCocartesianMap p p' m := by
  subst hm
  have h₁ := categoricalFibrations_stdSimplex_of_quasicategory p'
  have h₂ := categoricalFibrations_stdSimplex_of_quasicategory (m ≫ p')
  exact ⟨hp, (CartesianIntervalCorrespondence.isCocartesianFibration_iff_of_equivalence_over m p' h₁ h₂ h).1 hp,
    fun e he ↦ (CartesianIntervalCorrespondence.isCocartesianEdge_iff_of_equivalence_over m p' h₁ h₂ h e).1 he⟩

/-- The forgetful functor from coCartesian fibrations over the interval to ∞-categories over the
interval is injective on simplices. -/
theorem mono_nerve_forgetCocartesian :
    Mono (simplicialNerveFunctor.map forgetCocartesian.{u}) :=
  (NatTrans.mono_iff_mono_app _).2 fun ⟨⟨n⟩⟩ ↦ (mono_iff_injective _).2
    (injective_nerve_restrict (Set.subset_univ _) const_mem_degenerateEdges n)

/-- The forgetful functor from coCartesian fibrations over the interval to ∞-categories over the
interval is a categorical fibration. -/
theorem categoricalFibrations_nerve_forgetCocartesian :
    categoricalFibrations (simplicialNerveFunctor.map forgetCocartesian.{u}) := by
  let U := simplicialNerveFunctor.map forgetCocartesian.{u}
  have : Mono U := mono_nerve_forgetCocartesian
  have : InnerFibration U := innerFibration_nerve_restrict (Set.subset_univ _)
    const_mem_degenerateEdges const_mem_univ
  have := quasicategory_nerve const_mem_degenerateEdges.{u}
  refine categoricalFibrations_of_mono U fun x y e he hx ↦
    (mem_range_forgetCocartesian_iff e.edge).2 ?_
  have h₀ := (mem_range_forgetCocartesian_iff _).1 ((Subcomplex.range U).map
    (SimplexCategory.σ 0).op (e.src_eq.symm ▸ hx))
  have := quasicategory_total (show MarkedFibration degenerateEdges.{u} from obj e.edge 0)
  have := quasicategory_total (show MarkedFibration degenerateEdges.{u} from obj e.edge 1)
  exact isCocartesianMap_of_categoricalEquivalences (vertexMap_comp (Z := obj e.edge 0)
    (Z' := obj e.edge 1) _) (categoricalEquivalences_edgeMap e he) h₀.source

end HigherAlgebra.AdjointableDiagrams.MarkedFibration
