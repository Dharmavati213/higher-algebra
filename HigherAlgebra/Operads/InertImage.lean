module

public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CartesianInverseEdges

public section

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_endpoint opEdgeMap_comp)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operads

/-- Edgewise variant of the preservation argument in HTT, CartesianOvercategories.
Only the specified base edge needs a Cartesian lift. -/
private theorem cartesianImage {X O S : SSet.{u}} [S.Quasicategory]
    (p : X ⟶ O) (r : O ⟶ S) [InnerFibration r] (hp : IsCartesianFibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsCartesianEdge (p ≫ r) e)
    (g : (Δ[1] : SSet.{u}) ⟶ O) (ht : stdSimplex.δ 0 ≫ g = stdSimplex.δ 0 ≫ e ≫ p)
    (hb : g ≫ r = e ≫ p ≫ r) (hg : IsCartesianEdge r g) :
    IsCartesianEdge r (e ≫ p) := by
  have : InnerFibration p := hp.innerFibration
  have : InnerFibration (p ≫ r) := (innerFibration_iff _).mpr
    (innerFibrations.comp_mem _ _ (mem_innerFibrations p) (mem_innerFibrations r))
  obtain ⟨c, hc, hcp, hpc⟩ := hp.2 g (stdSimplex.δ 0 ≫ e) (by rw [Category.assoc, ht])
  have hrc : IsCartesianEdge r (c ≫ p) := hcp.symm ▸ hg
  have hcomp := isCartesianEdge_comp p r c hpc hrc
  -- Compare the given edge with the chosen lift over the same base edge.
  obtain ⟨t, h₀, h₁, h₂⟩ := exists_triangle_of_isCartesianEdge (p ≫ r) hcomp
    (e := e) hc (by rw [← Category.assoc, hcp, hb])
  have hu : IsCartesianEdge (p ≫ r) (stdSimplex.δ 2 ≫ t) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (p ≫ r) t
      (h₀.symm ▸ hcomp)).mpr (h₁.symm ▸ he)
  -- This comparison is Cartesian over a degenerate edge and hence invertible.
  let u := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t))
  have inv : Nonempty u.InvStruct := by
    apply LeanFormalizations.Quasicategories.invStruct_of_cartesian_of_map (p ≫ r)
    · simpa only [u, Edge.mk'_edge, Equiv.symm_apply_apply] using
        (isCartesianEdge_iff_shared _ _).mp hu
    · refine ⟨(Edge.InvStruct.invStructId
        (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e ≫ p ≫ r))).ofEq ?_⟩
      rw [Edge.id_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
        h₂, ← Category.assoc _ _ (e ≫ p ≫ r), stdSimplex_δ_two_comp_σ_zero, Category.assoc,
        stdSimplex.yonedaEquiv_σ_comp]
  -- Its image is still invertible. Cancel in the projected triangle.
  have first : IsCartesianEdge r (stdSimplex.δ 2 ≫ t ≫ p) := by
    apply (isCartesianEdge_iff_shared _ _).mpr
    refine LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct r _
      ⟨(inv.some.map p).ofEq ?_⟩
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
  have last : IsCartesianEdge r (stdSimplex.δ 0 ≫ t ≫ p) := by
    rw [← Category.assoc, h₀]
    exact hrc
  have long := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last r (t ≫ p) last).mp first
  rwa [← Category.assoc, h₁] at long

/-- A coCartesian fibration sends an edge coCartesian for the composite to a
coCartesian edge of the base whenever a base lift exists at its projected source.
The base map need only be an inner fibration. -/
theorem isCocartesianEdge_map_of_exists_lift {X O S : SSet.{u}} [S.Quasicategory]
    (p : X ⟶ O) (r : O ⟶ S) [InnerFibration r] (hp : IsCocartesianFibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsCocartesianEdge (p ≫ r) e)
    (g : (Δ[1] : SSet.{u}) ⟶ O) (hs : stdSimplex.δ 1 ≫ g = stdSimplex.δ 1 ≫ e ≫ p)
    (hb : g ≫ r = e ≫ p ≫ r) (hg : IsCocartesianEdge r g) :
    IsCocartesianEdge r (e ≫ p) := by
  have : S.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : InnerFibration (opFunctor.map r) :=
    (innerFibration_iff _).mpr
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations r).mp
        (mem_innerFibrations r))
  change IsCartesianEdge (opFunctor.map (p ≫ r)) (opEdgeMap e) at he
  rw [opFunctor.map_comp] at he
  change IsCartesianEdge (opFunctor.map r) (opEdgeMap (e ≫ p))
  rw [opEdgeMap_comp]
  apply cartesianImage _ _ hp _ he (opEdgeMap g) _ _ hg
  · rw [opEdgeMap_endpoint, ← opEdgeMap_comp, opEdgeMap_endpoint]
    exact congrArg LeanFormalizations.Quasicategories.opVertexMap hs
  · rw [← opEdgeMap_comp, ← opFunctor.map_comp, ← opEdgeMap_comp, hb]

end HigherAlgebra.Operads
