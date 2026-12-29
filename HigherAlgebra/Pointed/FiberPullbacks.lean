module

public import HigherAlgebra.Pointed.FiberSequences
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.ZeroObjects
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction
import HigherToposTheory.Chapter6.SliceCounitSquares

/-!
# Pullback squares and fiber sequences

Let `σ` be a pullback square in a quasicategory and suppose that its right edge has a fiber. Then
`σ` is the second square of a prism whose first square and whose long square are fiber sequences.
With the pasting law, statements about fiber sequences extend to all pullback squares.

If an edge has a fiber, then it has a pullback along any edge out of any zero object.

The file also shows that every initial object of a pointed quasicategory is a zero object.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open LeanFormalizations.Quasicategories (IsInitial IsPointed IsZero
  exists_edge_of_homotopyCategory_hom)
open SSet (Edge)
open SSet.HomotopyCategory (homMk)
open HigherAlgebra.Limits
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory]

/-- Two morphisms of the homotopy category with an initial source are equal. -/
private theorem homotopyCategory_hom_ext_of_isInitial {x y : C _⦋0⦌} (hx : IsInitial C x)
    (f g : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) : f = g := by
  obtain ⟨t⟩ := ((SimplicialMap.isHInitial_iff_isInitial x).2 hx).isInitial_homotopyCategory
  exact t.hom_ext f g

/-- In a pointed quasicategory every initial object is a zero object. -/
theorem isZero_of_isInitial (hC : IsPointed C) {x : C _⦋0⦌} (hx : IsInitial C x) :
    IsZero C x := by
  obtain ⟨z, hz⟩ := hC
  obtain ⟨s⟩ := ((SimplicialMap.isHInitial_iff_isInitial x).2 hx).isInitial_homotopyCategory
  obtain ⟨t⟩ := ((SimplicialMap.isHInitial_iff_isInitial z).2 hz.1).isInitial_homotopyCategory
  exact isZero_of_nonempty_iso hz ⟨t.uniqueUpToIso s⟩

/-- A pullback square whose right edge has a fiber is the second square of a prism whose first
square and whose long square are fiber sequences. -/
theorem exists_prism_isFiberSequence {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) (hf : HasFiber (squareRightEdge σ)) :
    ∃ P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C, rightSquareInclusion ≫ P = σ ∧
      IsFiberSequence (leftSquareInclusion ≫ P) ∧ IsFiberSequence (outerSquareInclusion ≫ P) := by
  obtain ⟨τ, hτ, hτσ⟩ := hf
  obtain ⟨xa, xb, ac, bc, hs⟩ := exists_isSquareWithSides σ
  obtain ⟨_, _, _, bc', ht⟩ := exists_isSquareWithSides τ
  have h₁₁ : τ.app (op ⦋0⦌) (squareShapeVertex 1 1) = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) :=
    ConcreteCategory.congr_hom (congr_app hτσ (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨x, xa', xb', ht'⟩ := exists_isSquareWithSides_of_cospan (σ := τ) (ac := ac)
    (bc := Edge.mk bc'.edge bc'.src_eq (bc'.tgt_eq.trans h₁₁)) (hs.bottom.trans hτσ.symm)
    ht.right
  obtain ⟨e, he₁, he₀⟩ := hτ.1.1.exists_hom (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))
  obtain ⟨P, hR, hO, hL, -, -⟩ := exists_prism_of_isPullbackSquare ht' hs hσ
    (bc := Edge.mk e he₁ he₀) (homotopyCategory_hom_ext_of_isInitial hτ.1.1 _ _)
  refine ⟨P, hR, ⟨?_, hL.2 hτ.2⟩, by rwa [hO]⟩
  have : (leftSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 0 1) =
      τ.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
    rw [← hO]
    exact congrArg (P.app (op ⦋0⦌)) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)
  rw [this]
  exact hτ.1

/-- If `f : b ⟶ e` has a fiber, then the cospan of `f` and any edge `z ⟶ e` from a zero object has
a pullback square. -/
theorem HasFiber.exists_isPullbackSquare {z b e : C _⦋0⦌} {f : Edge b e}
    (hf : HasFiber (SSet.yonedaEquiv.symm f.edge)) (hz : IsZero C z) (g : Edge z e) :
    ∃ (x : C _⦋0⦌) (xz : Edge x z) (xb : Edge x b) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare σ ∧ IsSquareWithSides σ xz xb g f := by
  obtain ⟨τ, hτ, hτf⟩ := hf
  obtain ⟨xa, xb, ac, bc, ht⟩ := exists_isSquareWithSides τ
  have h : f.edge = ac.edge := SSet.yonedaEquiv.symm.injective (hτf.symm.trans ht.bottom.symm)
  obtain rfl := (ac.src_eq.symm.trans (congrArg _ h.symm)).trans f.src_eq
  obtain rfl := (ac.tgt_eq.symm.trans (congrArg _ h.symm)).trans f.tgt_eq
  obtain ⟨i⟩ := nonempty_iso_of_isZero hz hτ.1
  obtain ⟨j, hj⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have ht' := (ht.of_edge_eq (bc' := bc) rfl rfl h rfl).swap
  exact RTopPullbacks.exists_isPullbackSquare_of_isIso_left (e := j) (hj ▸ i.isIso_hom)
    (homotopyCategory_hom_ext_of_isInitial hz.1 _ _)
    ⟨_, xb, xa, _, (isPullbackSquare_swap τ).2 hτ.2, ht'⟩

end HigherAlgebra.Pointed
