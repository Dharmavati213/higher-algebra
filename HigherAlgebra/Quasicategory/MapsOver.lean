module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
-- The proof of `functorSimplicialSetVertexEquiv_fst` unfolds `overMappingSpaceHomEquiv`. This
-- definition is not exposed, and no lemma describes its value on a general map.
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Equivalent maps over a base

Let `q : Y ⟶ S` be an inner fibration of quasicategories. If two maps `F, G : K ⟶ Y` are related by
a homotopy whose components are equivalences, then `F` and `G` send the same edges of `K` to
`q`-coCartesian edges.

This applies to maps over `S`. Isomorphic objects of the homotopy category of the simplicial set
`overMappingSpace X Y` of maps from `X` to `Y` over `S` are maps that are related by a homotopy over
`S` whose components are equivalences.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory (IsCocartesianEdge functorSimplicialSetEdgeEquiv
  functorSimplicialSetVertexEquiv overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom
  functionSpaceDiagramPoint uncurry_functionSpaceDiagramPoint)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SliceClassification (homEdge)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

section

variable {K Y S : SSet.{u}} [Y.Quasicategory] [S.Quasicategory] {q : Y ⟶ S} [InnerFibration q]
  {F G : K ⟶ Y}

/-- Two maps that are related by a homotopy whose components are equivalences send the same edges to
coCartesian edges. -/
theorem isCocartesianEdge_comp_iff_of_homotopy (H : SSet.Homotopy F G)
    (hH : ∀ x : K _⦋0⦌, IsIso (homMk (homEdge H x))) (e : (Δ[1] : SSet.{u}) ⟶ K) :
    IsCocartesianEdge q (e ≫ F) ↔ IsCocartesianEdge q (e ≫ G) := by
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  let d := Edge.mk' e
  obtain ⟨g, ⟨τ⟩⟩ := exists_compStruct (d.map F) (homEdge H _)
  have hg := homMk_comp_homMk τ
  obtain ⟨σ⟩ := nonempty_compStruct_iff.2
    ((HigherToposTheory.SliceClassification.homEdge_naturality H d).symm.trans hg)
  have hs := isCocartesianEdge_iff_of_compStruct (p := q) σ
    (isCocartesianEdge_of_isIso_homMk q (homEdge H _))
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ hs.symm
  · exact (isCocartesianEdge_iff_of_compStruct τ h).1
      (isCocartesianEdge_of_isIso_homMk q (homEdge H _))
  · obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (homEdge H _)).1 (hH _)
    have : IsIso (homMk I.inv) :=
      (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.invStructInv⟩
    obtain ⟨ρ⟩ := nonempty_compStruct_iff.2 (show homMk g ≫ homMk I.inv = homMk (d.map F) by
      rw [← hg, Category.assoc, homMk_comp_homMk I.homInvId, HomotopyCategory.homMk_id,
        Category.comp_id])
    exact (isCocartesianEdge_iff_of_compStruct ρ h).1 (isCocartesianEdge_of_isIso_homMk q I.inv)

end

variable {S : SSet.{u}} {X Y : Over S}

/-- The projection from `overMappingSpace X Y` to the simplicial set of all maps from `X` to `Y`
sends the vertex of a map over `S` to the vertex of the underlying map. -/
private theorem functorSimplicialSetVertexEquiv_fst (F : (overMappingSpace X Y) _⦋0⦌) :
    functorSimplicialSetVertexEquiv X.left Y.left
      ((pullback.fst ((ihom X.left).map Y.hom) (functionSpaceDiagramPoint X.hom)).app _ F) =
      (overMappingSpaceVertexEquiv X Y F).left := by
  have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply X Y
    (overMappingSpaceVertexEquiv X Y F)
  rw [Equiv.symm_apply_apply] at h
  have h' := congrArg (lift (𝟙 X.left) (stdSimplex.isTerminalObj₀.from X.left) ≫ ·) h
  beta_reduce at h'
  rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] at h'
  rw [← h', ← HigherToposTheory.lift_const_comp_ihom_ev]
  change _ = lift _ _ ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm F ≫ pullback.fst _ _)
  rw [HigherToposTheory.uncurry_eq_lift_ev', ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd_assoc]
  congr 2
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- Isomorphic objects of the homotopy category of `overMappingSpace X Y` are maps that are related
by a homotopy over `S` whose components are equivalences. -/
theorem exists_homotopy_of_iso [Y.left.Quasicategory] [(overMappingSpace X Y).Quasicategory]
    {F G : (overMappingSpace X Y) _⦋0⦌} (i : HomotopyCategory.mk F ≅ HomotopyCategory.mk G) :
    ∃ H : SSet.Homotopy (overMappingSpaceVertexEquiv X Y F).left
      (overMappingSpaceVertexEquiv X Y G).left,
      H.h ≫ Y.hom = fst X.left Δ[1] ≫ X.hom ∧
        ∀ x : X.left _⦋0⦌, IsIso (homMk (homEdge H x)) := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have : IsIso (homMk e) := by
    rw [he]
    exact inferInstanceAs (IsIso i.hom)
  let e' := e.map (pullback.fst ((ihom X.left).map Y.hom) (functionSpaceDiagramPoint X.hom))
  have : IsIso (homMk e') := by
    rw [← mapHomotopyCategory_map_homMk]
    exact Functor.map_isIso _ _
  let H := functorSimplicialSetEdgeEquiv _ _ (Edge.mk e'.edge
    (e'.src_eq.trans ((Equiv.eq_symm_apply _).2 (functorSimplicialSetVertexEquiv_fst F)))
    (e'.tgt_eq.trans ((Equiv.eq_symm_apply _).2 (functorSimplicialSetVertexEquiv_fst G))))
  refine ⟨H, ?_, fun x ↦ (isEquivalenceEdge_edge_iff _).1 ?_⟩
  · change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      ((pullback.fst ((ihom X.left).map Y.hom) (functionSpaceDiagramPoint X.hom)).app _ e.edge)) ≫
        Y.hom = _
    rw [← MonoidalClosed.uncurry_natural_right, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      pullback.condition, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)), uncurry_functionSpaceDiagramPoint]
  rw [HigherToposTheory.SliceClassification.homEdge_yoneda]
  exact (HigherToposTheory.isEquivalenceEdge_iff_pointwise (SSet.yonedaEquiv.symm e'.edge)).1
    ((isEquivalenceEdge_edge_iff e').2 this) x

end HigherAlgebra.Quasicategory
