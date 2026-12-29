module

public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianComposition

public section

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp opEdgeMap_endpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operads

/-- A coCartesian edge over a coCartesian edge is coCartesian for the composite. -/
theorem isCocartesianEdge_comp {X O S : SSet.{u}} (p : X ⟶ O) (r : O ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (hp : IsCocartesianEdge p e)
    (hr : IsCocartesianEdge r (e ≫ p)) : IsCocartesianEdge (p ≫ r) e :=
  (isCocartesianEdge_iff_shared _ _).mpr
    (LeanFormalizations.Quasicategories.isCocartesianEdge_comp p r e
      ((isCocartesianEdge_iff_shared _ _).mp hp) ((isCocartesianEdge_iff_shared _ _).mp hr))

/-- Two Cartesian lifts of the same edge with the same target differ by an equivalence.
Consequently, Cartesianity for a second inner fibration transfers between the lifts. -/
private theorem transfer {X S O : SSet.{u}} [S.Quasicategory] [O.Quasicategory]
    (q : X ⟶ S) [InnerFibration q] (p : X ⟶ O) [InnerFibration p]
    {c e : (Δ[1] : SSet.{u}) ⟶ X}
    (hc : IsCartesianEdge q c) (he : IsCartesianEdge q e)
    (ht : stdSimplex.δ 0 ≫ c = stdSimplex.δ 0 ≫ e) (hb : c ≫ q = e ≫ q)
    (hpc : IsCartesianEdge p c) : IsCartesianEdge p e := by
  obtain ⟨t, h₀, h₁, hq⟩ := exists_triangle_of_isCartesianEdge q hc ht hb
  have hfirst : IsCartesianEdge q (stdSimplex.δ 2 ≫ t) := by
    apply (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last q t (h₀.symm ▸ hc)).mpr
    rw [h₁]
    exact he
  -- The first edge lies over an identity in S.
  have hinv : Nonempty (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t))).InvStruct := by
    apply LeanFormalizations.Quasicategories.invStruct_of_cartesian_of_map q
    · rw [Edge.mk'_edge, Equiv.symm_apply_apply]
      exact (isCartesianEdge_iff_shared _ _).mp hfirst
    · refine ⟨(Edge.InvStruct.invStructId
        (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e ≫ q))).ofEq ?_⟩
      rw [Edge.id_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
        Category.assoc, hq, ← Category.assoc _ _ (e ≫ q),
        stdSimplex_δ_two_comp_σ_zero, Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
  have hpfirst : IsCartesianEdge p (stdSimplex.δ 2 ≫ t) :=
    (isCartesianEdge_iff_shared _ _).mpr
      (LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct p _ hinv)
  rw [← h₁]
  exact (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p t
    (h₀.symm ▸ hpc)).mp hpfirst

/-- Suppose the base admits a coCartesian lift of the image of the given edge at its
source. A coCartesian lift for the composite is then coCartesian for the first map.
The chosen lift in the base need not equal the image of the given edge. -/
theorem isCocartesianEdge_of_comp_of_exists_lift {X O S : SSet.{u}}
    [O.Quasicategory] [S.Quasicategory] (p : X ⟶ O) (r : O ⟶ S)
    [InnerFibration (p ≫ r)] (hp : IsCocartesianFibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsCocartesianEdge (p ≫ r) e)
    (hlift : ∃ g : (Δ[1] : SSet.{u}) ⟶ O, stdSimplex.δ 1 ≫ g = stdSimplex.δ 1 ≫ e ≫ p ∧
      g ≫ r = e ≫ p ≫ r ∧ IsCocartesianEdge r g) : IsCocartesianEdge p e := by
  obtain ⟨g, hs, hb, hg⟩ := hlift
  obtain ⟨c, hc, hcp, hpc⟩ := ((isCocartesianFibration_iff_shared p).mp hp).2
    (stdSimplex.δ 1 ≫ e) g (by rw [Category.assoc, hs])
  have cp := (isCocartesianEdge_iff_shared _ _).mpr hpc
  have cq := isCocartesianEdge_comp p r c cp (by rw [hcp]; exact hg)
  have : S.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : O.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : InnerFibration (opFunctor.map p) := hp.1
  have : InnerFibration (opFunctor.map (p ≫ r)) :=
    (innerFibration_iff _).mpr
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations _).mp
        (mem_innerFibrations _))
  apply transfer (opFunctor.map (p ≫ r)) (opFunctor.map p)
    (c := opEdgeMap c) (e := opEdgeMap e) cq he _ _ cp
  · rw [opEdgeMap_endpoint, opEdgeMap_endpoint]
    exact congrArg LeanFormalizations.Quasicategories.opVertexMap hc
  · rw [← opEdgeMap_comp, ← opEdgeMap_comp, ← Category.assoc, hcp, hb]

end HigherAlgebra.Operads
