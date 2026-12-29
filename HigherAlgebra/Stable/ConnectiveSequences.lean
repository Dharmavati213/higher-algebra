module

public import HigherAlgebra.Nerve.SmallNerve
public import HigherAlgebra.Stable.LeftCompletionFunctor
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherAlgebra.Limits.EventuallyConstantDiagrams
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.FiberSequences
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.LeftCompleteColimits
import HigherAlgebra.Stable.SuspensionObjects
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Stable.TruncationFunctors
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.FunctorFamilies

/-!
# Colimits of sequences with increasingly connective cofibers

Let `C` be a stable quasicategory with a left complete t-structure, and let `D` be a sequence in `C`
such that the cofiber of `D k ⟶ D m` is in degrees `≥ k + 1` for all `k ≤ m`. We prove that `D` has
a colimit (`IsTStructure.exists_isColimitDiagram_of_shift_cofiber`).

Because the t-structure is left complete, it is enough that the truncations of `D` to degrees `≤ n`
have colimits. For `n < k ≤ m` the fiber of `D k ⟶ D m` is in degrees `≥ n + 1`, so the truncation
sends this map to an equivalence. Hence the truncation of `D` is constant from `n + 1` on.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

omit [C.Quasicategory] in
/-- If a functor sends a square to a pushout square and one edge of the square to an equivalence,
then it sends the opposite edge to an equivalence. -/
private theorem isIso_homMk_map_of_isSquareWithSides {D : SSet.{u}} [D.Quasicategory] {L : C ⟶ D}
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {a x z y : C _⦋0⦌} {f : Edge a x} {p : Edge a z}
    {g : Edge x y} {q : Edge z y} (hs : IsSquareWithSides σ f p g q)
    (hp : IsIso (homMk (p.map L))) (hσ : IsPushoutSquare (σ ≫ L)) : IsIso (homMk (g.map L)) := by
  have key {b c : C _⦋0⦌} (e : Edge b c) {j : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
      (he : yonedaEquiv.symm e.edge = j ≫ σ) : yonedaEquiv (j ≫ σ ≫ L) = (e.map L).edge := by
    rw [← Category.assoc, ← he, yonedaEquiv_symm_comp, Equiv.apply_symm_apply, Edge.map_edge]
  have h := (isPushoutSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_one _
    (isIso_homMk_of_edge_eq _ (Edge.mk' _) (key p hs.top).symm hp)).1 hσ
  exact isIso_homMk_of_edge_eq (Edge.mk' _) _ (key g hs.bottom) h

/-- Let `a ⟶ x ⟶ y` be a fiber sequence and suppose that `a` is in the first class of a truncation
pair. Then the reflection to the second class sends `x ⟶ y` to an equivalence. -/
private theorem isIso_homMk_map_leftAdjoint (hC : IsStable C)
    {A B : ObjectProperty C.HomotopyCategory} (h : IsTruncationPair A B) {a x y : C _⦋0⦌}
    {f : Edge a x} {g : Edge x y} (hfg : HasFiberSequence f g) (ha : A (mk a))
    {L : C ⟶ (fullSubcategory C B : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι) : IsIso (homMk (g.map L)) := by
  have : (fullSubcategory C B : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨σ, z, p, q, hσ, hs⟩ := hfg
  have hz : IsZero C z := hs.corners.2.2.1 ▸ hσ.1
  have hL₀ {b : C _⦋0⦌} (hb : A (mk b)) : IsZero C (L.app (op ⦋0⦌) b).val :=
    h.isZero_of_mem hC (h.left_app_leftAdjoint hC (.inl le_rfl) hL hb)
      ((mem_fullSubcategory_obj_zero _ _).1 (L.app (op ⦋0⦌) b).2)
  have hz' : A (mk z) := (h.left_iff hC).2 fun _ _ ↦ ⟨hom_ext_of_isZero_left hz⟩
  -- The reflection sends the opposite side of the pushout square to a map of zero objects.
  have hp : IsIso (homMk (p.map L)) := by
    refine SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨_, rfl⟩ _ ?_
    obtain ⟨i⟩ := nonempty_iso_of_isZero (hL₀ ha) (hL₀ hz')
    exact (congrArg IsIso (hom_ext_of_isZero_left (hL₀ ha) _ i.hom)).mpr i.isIso_hom
  exact isIso_homMk_map_of_isSquareWithSides hs hp
    (hL.isColimitDiagram_comp (horn20RightConeIsoSquare.hom ≫ σ)
      ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ).2)

private theorem isTruncationPair_shift (hC : IsStable C) {P Q : ObjectProperty C.HomotopyCategory}
    (h : IsTStructure P Q) (n : ℤ) : IsTruncationPair (shift P (n + 1)) (shift Q n) := by
  simpa using h.isTruncationPair hC (n + 1)

private theorem exists_isColimitDiagram_comp_leftAdjoint (hC : IsStable C)
    {P Q : ObjectProperty C.HomotopyCategory} (h : IsTStructure P Q) {D : smallNerve.{u} ℕ ⟶ C}
    (hD : ∀ (k m : ℕ) (hm : k ≤ m) (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), IsCofiberSequence τ →
      squareTopEdge τ = nerveEdge (AsSmall.up.map (homOfLE hm)) ≫ D →
      shift P (k + 1) (mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)))) (n : ℤ)
    {L : C ⟶ (fullSubcategory C (shift Q n) : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C (shift Q n)).ι) :
    ∃ c : simplicialRightCone (smallNerve.{u} ℕ) ⟶ (fullSubcategory C (shift Q n) : SSet.{u}),
      simplicialRightConeDiagram.app _ ≫ c = D ≫ L ∧ IsColimitDiagram c := by
  have : (fullSubcategory C (shift Q n) : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  refine exists_isColimitDiagram_of_isIso_smallHom _ (n + 1).toNat fun k m φ hk ↦ ?_
  let g := (nerve.edgeMk (AsSmall.up.{0, 0, u}.map φ)).map D
  obtain ⟨a, f, hf⟩ := hC.exists_hasFiberSequence_left g
  refine isIso_homMk_map_leftAdjoint hC (isTruncationPair_shift hC h n) hf ?_ hL
  obtain ⟨c, l, ⟨τ, z, p, q, hτ, hs⟩, hc⟩ := hf.exists_rotate hC
  refine h.shift_left_antitone hC (show n + 1 ≤ (k : ℤ) by lia) _ ?_
  rw [← hc.shift_one_iff hC (isClosedUnderIsomorphisms_shift hC h.1 _), shift_shift hC h.1]
  rw [← hs.corners.2.2.2]
  exact hD k m (leOfHom φ) τ ((hC.isFiberSequence_iff_isCofiberSequence τ).1 hτ)
    (hs.left.symm.trans (yonedaEquiv_symm_comp _ _).symm)

/-- In a stable quasicategory with a left complete t-structure, a sequence `D` has a colimit if the
cofiber of `D k ⟶ D m` is in degrees `≥ k + 1` for all `k ≤ m`. -/
theorem IsTStructure.exists_isColimitDiagram_of_shift_cofiber (hC : IsStable C)
    {P Q : ObjectProperty C.HomotopyCategory} (h : IsTStructure P Q) (hQ : IsLeftComplete Q)
    {D : smallNerve.{u} ℕ ⟶ C}
    (hD : ∀ (k m : ℕ) (hm : k ≤ m) (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), IsCofiberSequence τ →
      squareTopEdge τ = nerveEdge (AsSmall.up.map (homOfLE hm)) ≫ D →
      shift P (k + 1) (mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    ∃ c : simplicialRightCone (smallNerve.{u} ℕ) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ c = D ∧ IsColimitDiagram c := by
  choose L hL using fun n : ℤ ↦ (isTruncationPair_shift hC h n).isReflectiveSubcategory hC
  exact h.exists_isColimitDiagram_of_isLeftComplete hC hQ hL D fun n ↦
    exists_isColimitDiagram_comp_leftAdjoint hC h hD n (hL n)

end HigherAlgebra.Stable
