module

public import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
public import HigherToposTheory.Chapter5.CoherentNervePostcomposition
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.RightMappingTranspose
-- The definitions `homToRightMappingSpace`, `rightMappingSpaceEdgeEquiv` and
-- `coherentNerveEdgePoint` are not exposed, and the proofs below need their formulas.
import all HigherToposTheory.Chapter2.CoherentNerveMappingVertices
import all HigherToposTheory.Chapter5.CoherentNervePostcomposition

/-!
# Mapping spaces of the nerve of a simplicial category

Let `C` be a simplicial category whose nerve is a quasicategory. For vertices `x` and `y` of the
nerve there is a map `CoherentNerve.homToMappingSpace x y` from the mapping simplicial set of `C`
to the right mapping space of the nerve. It is a homotopy equivalence if the mapping simplicial set
is a Kan complex, and it sends a vertex to the corresponding edge of the nerve.

The file shows that this map is compatible with composition. For an edge `e` from `y` to `z`, the
composition in `C` with the morphism of `e` corresponds to postcomposition with `e`, up to homotopy
(`CoherentNerve.nonempty_homotopy_homToMappingSpace_postcompose`).

The proof uses a map in the opposite direction in the localization of simplicial sets at weak
equivalences, for which the compatibility is known. It is a one-sided inverse of
`homToMappingSpace x y`. Maps to a Kan complex that agree in the localization are homotopic.
-/

public section

open CategoryTheory HigherToposTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpacePostcompose
  projectionMate projectionMate_counit rightMappingAdjunction_map_homEquiv_counit
  toKanHomotopyCategory isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace CoherentNerve

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "N" => simplicialNerveFunctor
local notation "vtx" => coherentNerveVertexEquiv
local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpace

private theorem nonempty_homotopy_of_map_eq {X Y : SSet.{u}} [Y.KanComplex] {f g : X ⟶ Y}
    (h : (Q).map f = (Q).map g) : Nonempty (SSet.Homotopy f g) := by
  rw [← toKanHomotopyCategory_map_eq_iff_homotopy]
  let K := toKanHomotopyCategory.{u}
  let hK := Localization.inverts K simplicialGeometricWeakEquivalences
  let F := Localization.lift K hK Q
  let η : Q ⋙ F ≅ K := Localization.fac K hK Q
  have h1 : K.map f = η.inv.app X ≫ F.map ((Q).map f) ≫ η.hom.app Y :=
    (Iso.eq_inv_comp (η.app X)).2 (η.hom.naturality f).symm
  have h2 : K.map g = η.inv.app X ≫ F.map ((Q).map g) ≫ η.hom.app Y :=
    (Iso.eq_inv_comp (η.app X)).2 (η.hom.naturality g).symm
  exact h1.trans ((congrArg (fun k ↦ η.inv.app X ≫ F.map k ≫ η.hom.app Y) h).trans h2.symm)

variable {C : SmallSimplicialCategory.{u}}

/-- The map from a mapping simplicial set of `C` to the right mapping space of the nerve. -/
noncomputable def homToMappingSpace (x y : ((N).obj C) _⦋0⦌) :
    (vtx C x ⟶[SSet.{u}] vtx C y) ⟶ RM x y :=
  homToRightMappingSpace x y ≫ (rightMappingSpaceIso x y).hom

/-- The map to the right mapping space is a homotopy equivalence for Kan complexes. -/
theorem hasSimplicialHomotopyInverse_homToMappingSpace [((N).obj C).Quasicategory]
    (x y : ((N).obj C) _⦋0⦌) [(vtx C x ⟶[SSet.{u}] vtx C y).KanComplex] :
    HasSimplicialHomotopyInverse (homToMappingSpace x y) := by
  have h := hasSimplicialHomotopyInverse_homToRightMappingSpace x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have : (HigherToposTheory.rightMappingSpace x y).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex _ _
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h
  refine (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 ?_
  rw [homToMappingSpace, Functor.map_comp]
  infer_instance

private theorem map_homToMappingSpace_comp (x y : ((N).obj C) _⦋0⦌) :
    (Q).map (homToMappingSpace x y) ≫ coherentNerveRightMappingToHom x y = 𝟙 _ := by
  let H := vtx C x ⟶[SSet.{u}] vtx C y
  let θ := homToMappingSpace x y
  let p := coherentRightMappingProjection.app (RM x y)
  let p' := coherentRightMappingProjection.app H
  let mate := (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app H
  let i1 : IsIso ((Q).map p) := Localization.inverts Q simplicialGeometricWeakEquivalences p
    (coherentRightMappingProjection_geometricWeakEquivalence _)
  let i2 : IsIso ((Q).map p') := Localization.inverts Q simplicialGeometricWeakEquivalences p'
    (coherentRightMappingProjection_geometricWeakEquivalence _)
  have h1 : p' ≫ θ = rightMappingRealization.map θ ≫ p :=
    (coherentRightMappingProjection.naturality θ).symm
  have h2 : rightMappingRealization.map θ ≫
      rightMappingRealization.map (rightMappingSpaceIso x y).inv ≫
        coherentNerveRightMappingComposite x y = p' := by
    have h3 : rightMappingRealization.map (coherentNerveRightMappingIso x y).hom ≫
        coherentRightMappingAdjunction.counit.app _ = coherentNerveRightMappingComposite x y := by
      rw [coherentNerveRightMappingIso_hom]
      exact rightMappingAdjunction_map_homEquiv_counit _ _
    rw [← h3, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    have h4 : (θ ≫ (rightMappingSpaceIso x y).inv) ≫ (coherentNerveRightMappingIso x y).hom =
        mate := by
      simp only [θ, homToMappingSpace, homToRightMappingSpace, Category.assoc,
        Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
      rfl
    exact (congrArg (fun k ↦ rightMappingRealization.map k ≫
      coherentRightMappingAdjunction.counit.app _) h4).trans (projectionMate_counit _ _ _)
  rw [← cancel_epi ((Q).map p'), ← Functor.map_comp_assoc, h1, Functor.map_comp_assoc,
    coherentNerveRightMappingToHom, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
    ← Functor.map_comp, h2]
  exact (Category.comp_id _).symm

/-- The maps to the right mapping spaces take composition with the morphism of an edge `e` to
postcomposition with `e`, up to homotopy. -/
theorem nonempty_homotopy_homToMappingSpace_postcompose [((N).obj C).Quasicategory]
    (x : ((N).obj C) _⦋0⦌) {y z : ((N).obj C) _⦋0⦌} (e : Edge y z)
    [(vtx C x ⟶[SSet.{u}] vtx C y).KanComplex] [(vtx C x ⟶[SSet.{u}] vtx C z).KanComplex] :
    Nonempty (SSet.Homotopy (homToMappingSpace x y ≫ rightMappingSpacePostcompose x e)
      (enrichedHomPostcompose (vtx C x) (coherentNerveEdgePoint e) ≫ homToMappingSpace x z)) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x z
  have i1 := isIso_coherentNerveRightMappingToHom x z
  apply nonempty_homotopy_of_map_eq
  rw [← cancel_mono (coherentNerveRightMappingToHom x z), Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, map_homToMappingSpace_comp,
    coherentNerveRightMappingToHom_postcompose, ← Category.assoc, map_homToMappingSpace_comp,
    Category.id_comp, Category.comp_id]

/-- The map to the right mapping space sends the morphism of an edge to this edge. -/
theorem rightMappingSpaceVertexEquiv_homToMappingSpace {x y : ((N).obj C) _⦋0⦌} (e : Edge x y) :
    LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y
      ((homToMappingSpace x y).app (op ⦋0⦌) (coherentNerveEdgeEquiv _ _ e.toCoherentNerveEdge)) =
        e :=
  rightMappingSpaceEdgeEquiv_homToRightMappingSpace e

/-- The enriched point of an edge of the nerve is given by the vertex that belongs to the edge. -/
theorem coherentNerveEdgePoint_eq {x y : ((N).obj C) _⦋0⦌} (e : Edge x y) :
    coherentNerveEdgePoint e = (vtx C x ⟶[SSet.{u}] vtx C y).unitHomEquiv.symm
      (coherentNerveEdgeEquiv _ _ e.toCoherentNerveEdge) := by
  rfl

/-- Every vertex of a mapping simplicial set is the morphism of an edge of the nerve. -/
theorem exists_coherentNerveEdgeEquiv_eq {x y : ((N).obj C) _⦋0⦌}
    (m : (vtx C x ⟶[SSet.{u}] vtx C y) _⦋0⦌) :
    ∃ e : Edge x y, coherentNerveEdgeEquiv _ _ e.toCoherentNerveEdge = m := by
  obtain ⟨e, he⟩ := Edge.toCoherentNerveEdge_surjective ((coherentNerveEdgeEquiv _ _).symm m)
  exact ⟨e, (congrArg _ he).trans (Equiv.apply_symm_apply _ _)⟩

end CoherentNerve

end HigherAlgebra
