module

public import HigherAlgebra.Pointed.FiberSequences
import HigherAlgebra.Limits.PullbackCancellation
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SliceCounitSquares

/-!
# Basic fiber sequences and their pasting

An isomorphism `y ⟶ x` of the homotopy category gives a fiber sequence `y ⟶ x ⟶ 0` and a fiber
sequence `0 ⟶ y ⟶ x`. The second one also exists as a cofiber sequence. Two fiber sequences
`w ⟶ x ⟶ y` and `x ⟶ y ⟶ c` that share an edge can be pasted to a pullback square, which presents
`w` as the loop object of `c`.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsZero exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Limits
open SSet (Edge)
open SSet.HomotopyCategory (homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory]

/-- An isomorphism `y ⟶ x` in the homotopy category gives a fiber sequence `y ⟶ x ⟶ z` for each
zero object `z`. -/
theorem exists_isFiberSequence_of_iso_left {x y z : C _⦋0⦌} (hz : IsZero C z)
    (i : SSet.HomotopyCategory.mk y ≅ SSet.HomotopyCategory.mk x) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = y ∧ σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = x ∧
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = z := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  obtain ⟨a, ha₁, ha₀⟩ := hz.2.exists_hom x
  obtain ⟨b, hb₁, hb₀⟩ := hz.2.exists_hom y
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal z).2 hz.2).isTerminal_homotopyCategory
  obtain ⟨s, hs⟩ := SliceClassification.exists_square_of_comp_eq e (Edge.mk b hb₁ hb₀)
    (Edge.mk a ha₁ ha₀) (Edge.id z) (t.hom_ext _ _)
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hs.corners
  exact ⟨s, ⟨h₂ ▸ hz, (isPullbackSquare_swap s).1
    (hs.swap.isPullbackSquare_of_isIso (he ▸ i.isIso_hom) (by rw [homMk_id]; infer_instance))⟩,
    h₀, h₁, h₃⟩

/-- An isomorphism `y ⟶ x` in the homotopy category gives a fiber sequence `z ⟶ y ⟶ x` for each
zero object `z`. -/
theorem exists_isFiberSequence_of_iso_right {x y z : C _⦋0⦌} (hz : IsZero C z)
    (i : SSet.HomotopyCategory.mk y ≅ SSet.HomotopyCategory.mk x) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = z ∧ σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = y ∧
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = x := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  obtain ⟨a, ha₁, ha₀⟩ := hz.1.exists_hom y
  obtain ⟨b, hb₁, hb₀⟩ := hz.1.exists_hom x
  obtain ⟨t⟩ := ((SimplicialMap.isHInitial_iff_isInitial z).2 hz.1).isInitial_homotopyCategory
  obtain ⟨s, hs⟩ := SliceClassification.exists_square_of_comp_eq (Edge.mk a ha₁ ha₀) (Edge.id z)
    e (Edge.mk b hb₁ hb₀) (t.hom_ext _ _)
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hs.corners
  exact ⟨s, ⟨h₂ ▸ hz, hs.isPullbackSquare_of_isIso (by rw [homMk_id]; infer_instance)
    (he ▸ i.isIso_hom)⟩, h₀, h₁, h₃⟩

/-- An isomorphism `y ⟶ x` in the homotopy category gives a cofiber sequence `z ⟶ y ⟶ x` for each
zero object `z`. -/
theorem exists_isCofiberSequence_of_iso_right {x y z : C _⦋0⦌} (hz : IsZero C z)
    (i : SSet.HomotopyCategory.mk y ≅ SSet.HomotopyCategory.mk x) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberSequence σ ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = z ∧ σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = y ∧
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = x := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  obtain ⟨a, ha₁, ha₀⟩ := hz.1.exists_hom y
  obtain ⟨b, hb₁, hb₀⟩ := hz.1.exists_hom x
  obtain ⟨t⟩ := ((SimplicialMap.isHInitial_iff_isInitial z).2 hz.1).isInitial_homotopyCategory
  obtain ⟨s, hs⟩ := SliceClassification.exists_square_of_comp_eq (Edge.mk a ha₁ ha₀) (Edge.id z)
    e (Edge.mk b hb₁ hb₀) (t.hom_ext _ _)
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hs.corners
  have key {v w : C _⦋0⦌} (f : Edge v w) (hf : IsIso (homMk f)) :
      IsEquivalenceEdge (SSet.yonedaEquiv.symm f.edge) :=
    isIso_homMk_of_edge_eq f _ (Equiv.apply_symm_apply _ _).symm hf
  exact ⟨s, ⟨h₂ ▸ hz, isPushoutSquare_of_isEquivalenceEdge_leftCylinderEndpoint s
    ((congrArg IsEquivalenceEdge hs.top).mp (key _ (by rw [homMk_id]; infer_instance)))
    ((congrArg IsEquivalenceEdge hs.bottom).mp (key _ (he ▸ i.isIso_hom)))⟩, h₀, h₁, h₃⟩

/-- Let `w ⟶ x ⟶ y` and `x ⟶ y ⟶ c` be fiber sequences with the same edge `x ⟶ y`. Pasting gives a
fiber sequence `w ⟶ 0 ⟶ c`, so `w` is a loop object of `c`. -/
theorem IsFiberSequence.exists_paste {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsFiberSequence σ)
    (hτ : IsFiberSequence τ) (h : squareTopEdge τ = squareRightEdge σ) :
    ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence ρ ∧
      ρ.app (op ⦋0⦌) (squareShapeVertex 0 0) = σ.app (op ⦋0⦌) (squareShapeVertex 0 0) ∧
      ρ.app (op ⦋0⦌) (squareShapeVertex 1 0) = σ.app (op ⦋0⦌) (squareShapeVertex 0 1) ∧
      ρ.app (op ⦋0⦌) (squareShapeVertex 1 1) = τ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
  obtain ⟨xa, xb, ac, bc, hs⟩ := exists_isSquareWithSides σ
  obtain ⟨ya, yb, ac', bc', ht⟩ := exists_isSquareWithSides τ
  have e : ya.edge = ac.edge :=
    SSet.yonedaEquiv.symm.injective (ht.left.trans (h.trans hs.bottom.symm))
  have h₀ := (ya.src_eq.symm.trans (congrArg _ e)).trans ac.src_eq
  have h₁ := (ya.tgt_eq.symm.trans (congrArg _ e)).trans ac.tgt_eq
  generalize τ.app (op ⦋0⦌) (squareShapeVertex 0 0) = a at *
  generalize τ.app (op ⦋0⦌) (squareShapeVertex 1 0) = b at *
  subst h₀ h₁
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom (homMk bc ≫ homMk ac')
  obtain ⟨ρ, xb', hρ, hr⟩ := ((isPullbackSquare_swap σ).2 hσ.2).exists_paste hτ.2 hs.swap
    (ht.of_edge_eq e.symm rfl rfl rfl) hk.symm
  obtain ⟨k₀, k₁, k₂, k₃⟩ := hr.corners
  exact ⟨ρ, ⟨k₂ ▸ hτ.1, hρ⟩, k₀, k₁, k₃⟩

end HigherAlgebra.Pointed
