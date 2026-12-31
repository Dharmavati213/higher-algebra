module

public import HigherAlgebra.Operad.Generalized.Criterion
public import HigherAlgebra.Operad.Generalized.FamilyEdges
public import HigherAlgebra.Operad.Generalized.PullbackFibers
import HigherAlgebra.Operad.Generalized.ContractibleZero
import HigherAlgebra.Operad.Generalized.ObjectsOverZero
import HigherAlgebra.Operad.Generalized.SquareExtensions
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.ProductProjection
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.SourceTransport
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Fibers of families of ∞-operads

-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits
  MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge nerveEdge)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ)

variable {C O : SSet.{u}} {p : O ⟶ C ⊗ FinitePointed.nerve.{u}} {c : C _⦋0⦌}

variable (p c) in
/-- The inclusion of the fiber over an object of `C`. -/
private noncomputable abbrev fiberι : familyFiber p c ⟶ O :=
  pullback.fst (p ≫ fst C FinitePointed.nerve.{u}) (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)

private theorem fiberι_comp_fst : fiberι p c ≫ p ≫ fst C FinitePointed.nerve.{u} =
    SSet.const c :=
  pullback.condition.trans (SSet.comp_const _ _)

variable (p c) in
/-- The fiber of `p : O ⟶ C ⊗ N(Fin∗)` over an object `c` of `C` is the base change of `p` along
the inclusion of `{c} ⊗ N(Fin∗)`. -/
theorem isPullback_familyFiber : IsPullback
    (pullback.fst (p ≫ fst C FinitePointed.nerve.{u}) (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
    (familyFiberMap p c) p (lift (SSet.const c) (𝟙 FinitePointed.nerve.{u})) := by
  refine ⟨⟨CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ pullback.lift s.fst (stdSimplex.isTerminalObj₀.from _) ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    fun s m h h' ↦ ?_⟩⟩
  · rw [Category.assoc, Category.assoc, lift_fst, SSet.comp_const]
    exact fiberι_comp_fst
  · rw [Category.assoc, Category.assoc, lift_snd, Category.comp_id]
  · rw [← Category.assoc, s.condition, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
  · exact pullback.lift_fst _ _ _
  · rw [pullback.lift_fst_assoc, ← Category.assoc, s.condition, Category.assoc, lift_snd,
      Category.comp_id]
  · exact pullback.hom_ext (h.trans (pullback.lift_fst _ _ _).symm)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem fiberι_over (x : (familyFiber p c) _⦋0⦌) :
    (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) ((fiberι p c).app _ x) = c := by
  apply const_vertex_injective
  rw [← SSet.const_comp, ← SSet.const_comp, Category.assoc, fiberι_comp_fst, SSet.comp_const]

private theorem exists_fiber_vertex {x : O _⦋0⦌}
    (hx : (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = c) :
    ∃ z : (familyFiber p c) _⦋0⦌, (fiberι p c).app _ z = x := by
  obtain ⟨z, hz, -⟩ := exists_vertex_of_isPullback (isPullback_familyFiber p c) (x := x)
    (t := (p ≫ snd C FinitePointed.nerve.{u}).app _ x) (by
      apply const_vertex_injective
      rw [← SSet.const_comp, ← SSet.const_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.const_comp, hx, Category.assoc, lift_fst, SSet.comp_const]
      · rw [Category.assoc, SSet.const_comp, Category.assoc, lift_snd, Category.comp_id])
  exact ⟨z, hz⟩

private theorem exists_fiber_edge {x y : (familyFiber p c) _⦋0⦌}
    (e : Edge ((fiberι p c).app _ x) ((fiberι p c).app _ y))
    (he : SSet.yonedaEquiv.symm e.edge ≫ p ≫ fst C FinitePointed.nerve.{u} = SSet.const c) :
    ∃ l : Edge x y, l.map (fiberι p c) = e := by
  obtain ⟨l, hl, -⟩ := exists_edge_of_isPullback (isPullback_familyFiber p c) e
    (e.map (p ≫ snd C FinitePointed.nerve.{u})) (by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Edge.map_edge,
        ← SSet.yonedaEquiv_symm_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, he, Category.assoc, lift_fst, SSet.comp_const]
      · simp only [Category.assoc, lift_snd, Category.comp_id])
  exact ⟨l, hl⟩

variable (p c) in
private theorem quasicategory_familyFiber [InnerFibration p] : (familyFiber p c).Quasicategory := by
  have : InnerFibration (familyFiberMap p c) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (isPullback_familyFiber p c) (mem_innerFibrations p))
  exact quasicategory_of_innerFibration (familyFiberMap p c)

private theorem isCocartesianLift_fiber {x y : (familyFiber p c) _⦋0⦌} {l : Edge x y}
    {M N : FinitePointed.{u}} {f : M ⟶ N}
    (h : EdgeOver (p ≫ snd C FinitePointed.nerve.{u}) (l.map (fiberι p c)) f)
    (h' : IsCocartesianEdge p (SSet.yonedaEquiv.symm (l.map (fiberι p c)).edge)) :
    IsCocartesianLift (familyFiberMap p c) l f :=
  ⟨h, HigherToposTheory.isCocartesianEdge_of_isPullback (isPullback_familyFiber p c) _ (by
    rwa [SSet.yonedaEquiv_symm_comp])⟩

variable [C.Quasicategory] [InnerFibration p]

/-- Inert morphisms have coCartesian lifts in the fibers over `C`, which are coCartesian for `p`. -/
private theorem exists_fiber_lift (h : HasFiberwiseInertLifts p) {M N : FinitePointed.{u}}
    {α : M ⟶ N} (hα : IsInert α) {x : (familyFiber p c) _⦋0⦌}
    (hx : (familyFiberMap p c).app _ x = ComposableArrows.mk₀ M) :
    ∃ (y : (familyFiber p c) _⦋0⦌) (l : Edge x y), IsCocartesianLift (familyFiberMap p c) l α ∧
      IsCocartesianLift (p ≫ snd C FinitePointed.nerve.{u}) (l.map (fiberι p c)) α ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm (l.map (fiberι p c)).edge) := by
  obtain ⟨y, e, he, he', heC⟩ := h.exists_edge hα (x := (fiberι p c).app _ x) hx
  rw [fiberι_over] at heC
  obtain ⟨y, rfl⟩ := exists_fiber_vertex (p := p) (c := c) (x := y) (by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← SSet.yonedaEquiv_symm_zero, ← e.δ_zero_yonedaEquiv_symm,
      Category.assoc, heC, SSet.comp_const])
  obtain ⟨l, rfl⟩ := exists_fiber_edge e heC
  exact ⟨y, l, isCocartesianLift_fiber he.1 he', he, he'⟩

variable [O.Quasicategory]

omit [O.Quasicategory] in
/-- The fibers of a family over `C` have coCartesian lifts of inert morphisms. -/
theorem HasFiberwiseInertLifts.hasInertLifts_familyFiberMap (h : HasFiberwiseInertLifts p) :
    HasInertLifts (familyFiberMap p c) := fun M N f hf x hx ↦ by
  obtain ⟨y, l, hl, -⟩ := exists_fiber_lift h hf hx
  exact ⟨y, l, hl⟩

/-- The inclusion of a fiber sends coCartesian lifts of inert morphisms to coCartesian edges. -/
private theorem isCocartesianLift_map_fiberι (h : HasFiberwiseInertLifts p)
    {x y : (familyFiber p c) _⦋0⦌} {l : Edge x y} {M N : FinitePointed.{u}} {f : M ⟶ N}
    (hf : IsInert f) (hl : IsCocartesianLift (familyFiberMap p c) l f) :
    IsCocartesianLift (p ≫ snd C FinitePointed.nerve.{u}) (l.map (fiberι p c)) f := by
  have := quasicategory_familyFiber p c
  have : InnerFibration (p ≫ snd C FinitePointed.nerve.{u}) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  obtain ⟨y', l', hl₁, hl₂, -⟩ := exists_fiber_lift h hf hl.1.source
  obtain ⟨k, hk, ⟨τ⟩, -⟩ := hl₁.exists_invStruct hl
  refine ⟨hl.1, (isCocartesianEdge_iff_of_compStruct (τ.map (fiberι p c)) hl₂.2).1 ?_⟩
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (k.map (fiberι p c))).2
    (hk.map fun I ↦ I.map _)
  exact isCocartesianEdge_of_isIso_homMk _ _

/-- If objects are products relative to `p` along inert edges, then the same holds in the fibers
over `C`. -/
theorem HasInertProducts.familyFiberMap (h : HasFiberwiseInertLifts p)
    (h' : HasInertProducts p (p ≫ snd C FinitePointed.nerve.{u})) :
    HasInertProducts (familyFiberMap p c) (familyFiberMap p c) := by
  intro N x hx z e he a ha ha'
  refine isRelativeLimitDiagram_of_isPullback (isPullback_familyFiber p c)
    (h' N ((fiberι p c).app _ x) hx _ (fun i ↦ (e i).map (fiberι p c))
      (fun i ↦ isCocartesianLift_map_fiberι h (FinitePointed.isInert_ρ N i) (he i)) _ ?_ fun j ↦ ?_)
  · rw [← Category.assoc, ha, SSet.const_comp]
  · rw [← Category.assoc, ha', SSet.yonedaEquiv_symm_comp]
    rfl

end HigherAlgebra.Operad
