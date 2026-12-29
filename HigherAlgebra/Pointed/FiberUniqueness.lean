module

public import HigherAlgebra.Pointed.FiberSequences
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Uniqueness of fiber sequences

In a quasicategory, two cofiber sequences with the same top edge are homotopic, because the map
from cofiber sequences to their top edges is a trivial Kan fibration onto the arrows that have a
cofiber. It follows that a functor which preserves one cofiber sequence on an edge preserves all of
them. The dual statements for fiber sequences follow by passage to the opposite quasicategory.

The zero object of a fiber or cofiber sequence can be replaced without a change of the other three
vertices.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}

omit [C.Quasicategory] in
private theorem exists_vertex (hσ : IsCofiberSequence σ) :
    ∃ x : (cofiberSequences C : SSet.{u}) _⦋0⦌,
      (cofiberSequences C).ι.app (op ⦋0⦌) x = SSet.functionSpaceVertexEquiv _ C σ ∧
      (topEdge C).app (op ⦋0⦌) x = SSet.functionSpaceVertexEquiv _ C (squareTopEdge σ) := by
  refine ⟨⟨SSet.functionSpaceVertexEquiv _ C σ, (mem_fullSubcategory_obj_zero _ _).2 ?_⟩, rfl,
    SSet.functionSpaceVertexEquiv_pre SSet.ι₀ σ⟩
  change IsCofiberSequence ((SSet.functionSpaceVertexEquiv _ C).symm
    (SSet.functionSpaceVertexEquiv _ C σ))
  rwa [Equiv.symm_apply_apply]

/-- Two cofiber sequences with the same top edge are homotopic. -/
theorem IsCofiberSequence.areHomotopic (hσ : IsCofiberSequence σ) (hτ : IsCofiberSequence τ)
    (h : squareTopEdge σ = squareTopEdge τ) : AreHomotopic σ τ := by
  obtain ⟨θ, hθ, ht⟩ := exists_trivialKanFibrations_topEdge (C := C) ⟨_, hσ.1⟩
  obtain ⟨x, hx, hx'⟩ := exists_vertex hσ
  obtain ⟨y, hy, hy'⟩ := exists_vertex hτ
  have h₁ : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) ≫ θ = SSet.const y ≫ θ := by
    rw [← cancel_mono (arrowsWithCofiber C).ι, Category.assoc, Category.assoc, hθ,
      SSet.const_comp, SSet.const_comp, hx', hy', h]
  have h₂ := ((areHomotopic_of_comp_trivialKanFibration ht h₁).comp_right
      (cofiberSequences C).ι).iso_app_zero (SSet.stdSimplex.obj₀Equiv.symm 0)
  rw [SSet.const_comp, SSet.const_comp, hx, hy] at h₂
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound h₂)

/-- If a functor sends one cofiber sequence to a cofiber sequence, then it does so for all cofiber
sequences with the same top edge. -/
theorem IsCofiberSequence.comp_of_squareTopEdge_eq (F : C ⟶ D) (hσ : IsCofiberSequence σ)
    (hτ : IsCofiberSequence τ) (h : squareTopEdge σ = squareTopEdge τ)
    (hF : IsCofiberSequence (σ ≫ F)) : IsCofiberSequence (τ ≫ F) :=
  (isCofiberSequence_iff_of_areHomotopic ((hσ.areHomotopic hτ h).comp_right F)).1 hF

/-- If a functor sends one fiber sequence to a fiber sequence, then it does so for all fiber
sequences with the same right edge. -/
theorem IsFiberSequence.comp_of_squareRightEdge_eq (F : C ⟶ D) (hσ : IsFiberSequence σ)
    (hτ : IsFiberSequence τ) (h : squareRightEdge σ = squareRightEdge τ)
    (hF : IsFiberSequence (σ ≫ F)) : IsFiberSequence (τ ≫ F) := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  have e (ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
      oppositeSquare ρ ≫ SSet.opFunctor.map F = oppositeSquare (ρ ≫ F) := by
    simp [oppositeSquare]
  rw [← isCofiberSequence_oppositeSquare_iff, ← e] at hF ⊢
  rw [← isCofiberSequence_oppositeSquare_iff] at hσ hτ
  refine hσ.comp_of_squareTopEdge_eq _ hτ ?_ hF
  rw [squareTopEdge_oppositeSquare, squareTopEdge_oppositeSquare, h]

/-- Two cofibers of the same edge are isomorphic in the homotopy category. -/
theorem IsCofiberSequence.nonempty_iso (hσ : IsCofiberSequence σ) (hτ : IsCofiberSequence τ)
    (h : squareTopEdge σ = squareTopEdge τ) :
    Nonempty (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ≅
      SSet.HomotopyCategory.mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1))) :=
  (hσ.areHomotopic hτ h).iso_app_zero _

/-- Two fibers of the same edge are isomorphic in the homotopy category. -/
theorem IsFiberSequence.nonempty_iso (hσ : IsFiberSequence σ) (hτ : IsFiberSequence τ)
    (h : squareRightEdge σ = squareRightEdge τ) :
    Nonempty (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ≅
      SSet.HomotopyCategory.mk (τ.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
  obtain ⟨xa, xb, ac, bc, hs⟩ := exists_isSquareWithSides σ
  obtain ⟨ya, yb, ac', bc', ht⟩ := exists_isSquareWithSides τ
  have e : ac.edge = ac'.edge :=
    SSet.yonedaEquiv.symm.injective (hs.bottom.trans (h.trans ht.bottom.symm))
  have h₀ := (ac.src_eq.symm.trans (congrArg _ e)).trans ac'.src_eq
  have h₁ := (ac.tgt_eq.symm.trans (congrArg _ e)).trans ac'.tgt_eq
  generalize σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = a at *
  generalize σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = c at *
  subst h₀ h₁
  obtain ⟨i⟩ := nonempty_iso_of_isZero hσ.1 hτ.1
  obtain ⟨t⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hσ.1.1).isInitial_homotopyCategory
  have H := (hτ.2.isPullbackObject (ht.of_edge_eq (ac' := ac) rfl rfl e rfl)).symm.isIso_comp
    i.hom
  rw [t.hom_ext (i.hom ≫ homMk bc') (homMk bc)] at H
  exact ((hσ.2.isPullbackObject hs).symm).nonempty_iso H

/-- The simplices of the square that do not contain the vertex 01. -/
private def avoidZero : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).Subcomplex where
  obj n := {x | ∀ v : ⦋0⦌ ⟶ n.unop,
    ((Δ[1] : SSet.{u}) ⊗ Δ[1]).map v.op x ≠ squareShapeVertex 0 1}
  map f x hx v := by
    have := hx (v ≫ f.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp, ConcreteCategory.comp_apply] at this

/-- The zero object of a square can be replaced by any other zero object. The new square has the
same right edge and the same top edge, and it is homotopic to the old one. -/
theorem exists_square_of_isZero
    (hσ : IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) {z : C _⦋0⦌} (hz : IsZero C z) :
    ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, τ.app (op ⦋0⦌) (squareShapeVertex 0 1) = z ∧
      squareRightEdge τ = squareRightEdge σ ∧ squareTopEdge τ = squareTopEdge σ ∧
        AreHomotopic σ τ := by
  obtain ⟨τ, h₁, h₂, h₃⟩ := exists_areHomotopic_replace_vertex avoidZero.ι
    (v := squareShapeVertex 0 1) (fun x h => x.2 (𝟙 _) (by
      rw [op_id, CategoryTheory.Functor.map_id]; exact h)) σ
    (nonempty_iso_of_isZero hσ hz)
  have key {K : SSet.{u}} (i : K ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
      (hi : ∀ x : K _⦋0⦌, i.app (op ⦋0⦌) x ≠ squareShapeVertex 0 1) : i ≫ τ = i ≫ σ := by
    have hr : SSet.Subcomplex.range i ≤ avoidZero := by
      rintro n _ ⟨x, rfl⟩ v
      rw [← NatTrans.naturality_apply]
      exact hi _
    rw [← SSet.Subcomplex.lift_ι i hr, Category.assoc, Category.assoc, h₂]
  refine ⟨τ, h₁, key _ fun x h => ?_, key _ fun x h => ?_, h₃⟩
  · have h' := congrArg (fun q => SSet.stdSimplex.asOrderHom q.1 0) h
    exact (show (1 : Fin 2) ≠ 0 by decide) h'
  · have h' := congrArg (fun q => SSet.stdSimplex.asOrderHom q.2 0) h
    exact (show (0 : Fin 2) ≠ 1 by decide) h'

end HigherAlgebra.Pointed
