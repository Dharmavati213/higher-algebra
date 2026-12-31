module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import LeanFormalizations.Quasicategories.CartesianComposition

/-!
# The projection of a product of quasicategories

Let `C` and `D` be quasicategories. We describe the triangles, the coCartesian edges and some
relative limits for the projection `C ⊗ D ⟶ D`.

* A triangle of edges in a product commutes if and only if its two components commute
  (`nonempty_compStruct_prod_iff`).
* An edge of `C ⊗ D` is coCartesian for the projection to `D` if and only if its component in `C` is
  an equivalence (`isCocartesianEdge_snd_iff`).
* A square in `C ⊗ D` is a limit relative to the projection to `D` if two opposite edges of its
  component in `C` are equivalences (`isRelativeLimitDiagram_snd_of_isEquivalenceEdge`).

We also record that coCartesian edges for a composite are detected by the first map if their image
is coCartesian for the second map (`isCocartesianEdge_comp_iff_of_image`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge horn22LeftConeIsoSquare)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C D X S T : SSet.{u}}

/-- Suppose that the image of an edge is coCartesian for the second map. Then the edge is
coCartesian for the composite if and only if it is coCartesian for the first map. -/
theorem isCocartesianEdge_comp_iff_of_image (p : X ⟶ S) [InnerFibration p] (q : S ⟶ T)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (h : IsCocartesianEdge q (e ≫ p)) :
    IsCocartesianEdge (p ≫ q) e ↔ IsCocartesianEdge p e := by
  open LeanFormalizations.Quasicategories in
  have : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations p).1 (mem_innerFibrations p))
  rw [HigherToposTheory.isCocartesianEdge_iff_shared,
    isCocartesianEdge_iff_isCartesianEdge_op] at h ⊢
  rw [HigherToposTheory.isCocartesianEdge_iff_shared, isCocartesianEdge_iff_isCartesianEdge_op,
    opFunctor.map_comp]
  exact isCartesianEdge_comp_iff _ _ _ (by rwa [← opEdgeMap_comp])

/-- A triangle of edges in a product commutes if and only if both components commute. -/
theorem nonempty_compStruct_prod_iff {x y z : (C ⊗ D) _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} : Nonempty (Edge.CompStruct e f g) ↔
      Nonempty (Edge.CompStruct (e.map (fst C D)) (f.map (fst C D)) (g.map (fst C D))) ∧
        Nonempty (Edge.CompStruct (e.map (snd C D)) (f.map (snd C D)) (g.map (snd C D))) := by
  refine ⟨fun ⟨τ⟩ ↦ ⟨⟨τ.map _⟩, ⟨τ.map _⟩⟩, ?_⟩
  rintro ⟨⟨τ⟩, ⟨σ⟩⟩
  exact ⟨Edge.CompStruct.mk (X := C ⊗ D) (τ.simplex, σ.simplex) (Prod.ext τ.d₂ σ.d₂)
    (Prod.ext τ.d₀ σ.d₀) (Prod.ext τ.d₁ σ.d₁)⟩

private theorem quasicategory_terminal : (⊤_ SSet.{u}).Quasicategory := by
  refine (quasicategory_iff_innerFibration _).2 ?_
  rw [terminal.hom_ext (terminal.from _) (𝟙 _)]
  exact (innerFibration_iff _).2 (innerFibrations.id_mem _)

variable [C.Quasicategory]

/-- An edge of a quasicategory is an equivalence if and only if it is coCartesian over the point. -/
private theorem isCocartesianEdge_point_iff (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsCocartesianEdge (terminal.from C) e ↔ IsEquivalenceEdge e := by
  have : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  have : (⊤_ SSet.{u}).Quasicategory := quasicategory_terminal
  constructor
  · intro h
    refine (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
      (nonempty_invStruct_of_isCocartesianEdge (p := terminal.from C) _ ?_
        ⟨(Edge.InvStruct.invStructId ((terminal.from C).app _ (C.δ 1 (SSet.yonedaEquiv e)))).ofEq ?_⟩)
    · rwa [Edge.mk'_edge, Equiv.symm_apply_apply]
    · apply SSet.yonedaEquiv.symm.injective
      exact terminal.hom_ext _ _
  · intro h
    have : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))) := h
    simpa using isCocartesianEdge_of_isIso_homMk (terminal.from C) (Edge.mk' (SSet.yonedaEquiv e))

omit [C.Quasicategory] in
private theorem isPullback_prod :
    IsPullback (fst C D) (snd C D) (terminal.from C) (terminal.from D) :=
  ⟨⟨terminal.hom_ext _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift s.fst s.snd)
    (fun _ ↦ lift_fst _ _) (fun _ ↦ lift_snd _ _) fun _ _ h h' ↦
      CartesianMonoidalCategory.hom_ext _ _ (h.trans (lift_fst _ _).symm)
        (h'.trans (lift_snd _ _).symm)⟩⟩

/-- An edge of a product is coCartesian for the second projection if and only if its first component
is an equivalence. -/
theorem isCocartesianEdge_snd_iff [D.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ C ⊗ D) :
    IsCocartesianEdge (snd C D) e ↔ IsEquivalenceEdge (e ≫ fst C D) := by
  have : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  have : (⊤_ SSet.{u}).Quasicategory := quasicategory_terminal
  rw [← isCocartesianEdge_point_iff]
  refine ⟨fun h ↦ ?_, HigherToposTheory.isCocartesianEdge_of_isPullback isPullback_prod _⟩
  let d := Edge.mk' (SSet.yonedaEquiv e)
  let i := Edge.id ((fst C D).app _ ((C ⊗ D).δ 1 (SSet.yonedaEquiv e)))
  have hi : IsIso (HomotopyCategory.homMk i) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have := isCocartesianEdge_map_of_isPullback isPullback_prod d
    (by rwa [Edge.mk'_edge, Equiv.symm_apply_apply]) i
    (isCocartesianEdge_of_isIso_homMk _ i)
    (SSet.yonedaEquiv.symm.injective (terminal.hom_ext _ _))
  rwa [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Edge.mk'_edge, Equiv.symm_apply_apply] at this

/-- A square in a product is a limit relative to the second projection if two opposite edges of its
first component are equivalences. -/
theorem isRelativeLimitDiagram_snd_of_isEquivalenceEdge {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C ⊗ D}
    (h₀ : IsEquivalenceEdge (ι₀ ≫ σ ≫ fst C D)) (h₁ : IsEquivalenceEdge (ι₁ ≫ σ ≫ fst C D)) :
    IsRelativeLimitDiagram (snd C D) (horn22LeftConeIsoSquare.hom ≫ σ) := by
  have : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  have h : HigherToposTheory.IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ σ ≫ fst C D) :=
    HigherToposTheory.isPullbackSquare_of_isEquivalenceEdge_ι _ h₀ h₁
  have e : (horn22LeftConeIsoSquare.hom ≫ σ) ≫ fst C D =
    horn22LeftConeIsoSquare.hom ≫ σ ≫ fst C D := Category.assoc _ _ _
  exact isRelativeLimitDiagram_of_isPullback isPullback_prod
    ((HigherToposTheory.isRelativeLimitDiagram_terminal_iff _).2 (e ▸ h))

end HigherAlgebra.Quasicategory
