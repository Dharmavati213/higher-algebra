module

public import HigherAlgebra.Stable.FiberSequences
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherAlgebra.Limits.PushoutLocality
import HigherAlgebra.Quasicategories.ContractibleMappingSpaces
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter6.FiniteLimitsFromPullbacks
import HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction

/-!
# Fiber sequences and mapping spaces

Let `A` be a class of objects of a stable quasicategory that contains the suspensions of its
objects, and let `w` be an object such that all maps from the objects of `A` to `w` in the homotopy
category are zero. Then the mapping spaces from the objects of `A` to `w` are contractible. Hence
for a fiber sequence `a ⟶ x ⟶ b` with `a` in `A` the maps from `b` to `w` and the maps from `x` to
`w` form equivalent mapping spaces.

The objects `w` with this property contain the zero objects and are closed under extensions and
fibers. So they are closed under finite limits, and the first statement follows from the case of the
homotopy category.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open LeanFormalizations.Quasicategories (IsFinal IsZero exists_edge_of_homotopyCategory_hom
  leftMappingSpace)
open HigherToposTheory.LocalEquivalences (nativePrecomposition)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {A : ObjectProperty C.HomotopyCategory}

/-- The objects that receive at most one map from each object of `A`. -/
private def orthogonal (A : ObjectProperty C.HomotopyCategory) :
    ObjectProperty C.HomotopyCategory := fun X ↦ ∀ a : C _⦋0⦌, A (mk a) → Subsingleton (mk a ⟶ X)

private theorem orthogonal_middle {a x b : C _⦋0⦌} {f : Edge a x} {g : Edge x b}
    (hfg : HasFiberSequence f g) (ha : orthogonal A (mk a)) (hb : orthogonal A (mk b)) :
    orthogonal A (mk x) :=
  fun t ht ↦ hfg.subsingleton_hom (ha t ht) (hb t ht)

private theorem orthogonal_first (hC : IsStable C)
    (hA : ∀ {x y : C _⦋0⦌}, IsSuspension x y → A (mk x) → A (mk y)) {a x b : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} (hfg : HasFiberSequence f g) (hx : orthogonal A (mk x))
    (hb : orthogonal A (mk b)) : orthogonal A (mk a) := by
  obtain ⟨d, k, hk, hd⟩ := hfg.exists_rotate_back hC
  refine orthogonal_middle hk (fun t ht ↦ ?_) hx
  obtain ⟨t', ht'⟩ := hC.exists_isSuspension t
  exact (ht'.subsingleton_hom_iff hC hd).1 (hb t' (hA ht' ht))

private theorem isStableUnderFiniteLimits_orthogonal (hC : IsStable C)
    (hA : ∀ {x y : C _⦋0⦌}, IsSuspension x y → A (mk x) → A (mk y)) :
    IsStableUnderFiniteLimits (orthogonal A) := by
  have : (orthogonal A).IsClosedUnderIsomorphisms :=
    ⟨fun e hX a ha ↦ have := hX a ha; (Iso.homToEquiv e (Z := mk a)).symm.subsingleton⟩
  have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  refine isStableUnderFiniteLimits_of_isFinal_of_isPullbackObject
    (isStable_op_iff.2 hC).admitsFiniteColimits (fun x hx a _ ↦ ?_) ?_
  · obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
    exact ⟨t.hom_ext⟩
  rintro a b c x _ _ ⟨s, xa, xb, ac, bc, hs, hsides, rfl, rfl⟩ ha hb hc
  -- The fiber of `x ⟶ b` is also the fiber of `a ⟶ c`.
  obtain ⟨k, i, hi⟩ := hC.exists_hasFiberSequence_left xb
  obtain ⟨τ, z, p, q, hτ, hτs⟩ := id hi
  obtain ⟨ρ, j, hρ, hρs⟩ := ((isPullbackSquare_swap τ).2 hτ.2).exists_paste
    ((isPullbackSquare_swap s).2 hs) hτs.swap hsides.swap
      (exists_edge_of_homotopyCategory_hom (homMk q ≫ homMk bc)).choose_spec.symm
  have hj : HasFiberSequence j ac := by
    refine ⟨_, z, p, _, ⟨?_, (isPullbackSquare_swap ρ).2 hρ⟩, hρs.swap⟩
    rw [hρs.swap.corners.2.2.1, ← hτs.corners.2.2.1]
    exact hτ.1
  exact orthogonal_middle hi (orthogonal_first hC hA hj ha hc) hb

/-- Let `A` be a class of objects that contains the suspensions of its objects. If an object `w`
receives at most one map from each object of `A` in the homotopy category, then the mapping spaces
from the objects of `A` to `w` are contractible. -/
theorem IsStable.isWeaklyContractible_leftMappingSpace (hC : IsStable C)
    (hA : ∀ {x y : C _⦋0⦌}, IsSuspension x y → A (mk x) → A (mk y)) {a w : C _⦋0⦌}
    (ha : A (mk a)) (hw : ∀ a : C _⦋0⦌, A (mk a) → Subsingleton (mk a ⟶ mk w)) :
    IsWeaklyContractible (leftMappingSpace a w) := by
  refine isWeaklyContractible_leftMappingSpace_of_isStableUnderFiniteLimits
    hC.exists_isInfinityLimit (isStableUnderFiniteLimits_orthogonal hC hA) (fun v hv ↦ ?_) hw
  have := hv a ha
  obtain ⟨z, hz⟩ := hC.1
  obtain ⟨e⟩ := nonempty_edge_of_isZero_right hz a
  obtain ⟨e'⟩ := nonempty_edge_of_isZero_left hz v
  exact ⟨⟨⟨homMk e ≫ homMk e'⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- Let `A` be a class of objects that contains the suspensions of its objects, and let `w` be an
object that receives at most one map from each object of `A` in the homotopy category. For a fiber
sequence `a ⟶ x ⟶ b` with `a` in `A`, composition with `x ⟶ b` gives an equivalence from the
mapping space from `b` to `w` to the mapping space from `x` to `w`. -/
theorem HasFiberSequence.isIso_nativePrecomposition (hC : IsStable C)
    (hA : ∀ {x y : C _⦋0⦌}, IsSuspension x y → A (mk x) → A (mk y)) {a x b w : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} (hfg : HasFiberSequence f g) (ha : A (mk a))
    (hw : ∀ a : C _⦋0⦌, A (mk a) → Subsingleton (mk a ⟶ mk w)) :
    IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm g.edge)) := by
  obtain ⟨σ, z, p, q, hσ, hs⟩ := hfg
  have hz : IsZero C z := hs.corners.2.2.1 ▸ hσ.1
  have key := isIso_nativePrecomposition_of_isWeaklyContractible p
    (hC.isWeaklyContractible_leftMappingSpace hA ha hw)
    (hC.isWeaklyContractible_leftMappingSpace
      (A := fun X ↦ IsZero C (SSet.HomotopyCategory.objEquiv X)) (fun hs hx ↦ hs.isZero hC hx) hz
      fun a ha ↦ ⟨hom_ext_of_isZero_left (z := a) ha⟩)
  rw [hs.top] at key
  rw [hs.bottom]
  exact ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ).2.isIso_nativePrecomposition
    (hC.admitsFiniteColimits (Λ[2, 0] : SSet.{u})) w key

/-- Let `A` be a class of objects closed under suspensions and loop objects, and let `w` be an
object with at most one map to each object of `A` in the homotopy category. For a fiber sequence
`a ⟶ x ⟶ b` with `a` in `A`, composition with `x ⟶ b` gives an equivalence from the mapping space
from `w` to `x` to the mapping space from `w` to `b`. This is stated in the opposite
quasicategory. -/
theorem HasFiberSequence.isIso_nativePrecomposition_opEdge (hC : IsStable C)
    (hA : ∀ {x y : C _⦋0⦌}, IsSuspension x y → (A (mk x) ↔ A (mk y))) {a x b w : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} (hfg : HasFiberSequence f g) (ha : A (mk a))
    (hw : ∀ a : C _⦋0⦌, A (mk a) → Subsingleton (mk w ⟶ mk a)) :
    letI : C.op.Quasicategory := HigherToposTheory.quasicategory_op
    IsIso (nativePrecomposition (SSet.opObjEquiv.symm w)
      (SSet.yonedaEquiv.symm (opEdge g).edge)) := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hC' := isStable_op_iff.2 hC
  obtain ⟨d, k, hk, hd⟩ := (hfg.op hC).exists_rotate_back hC'
  obtain ⟨d, rfl⟩ := SSet.opObjEquiv.symm.surjective d
  refine hk.isIso_nativePrecomposition hC' (A := oppositeObjectProperty A) (fun {x y} hs hx ↦ ?_)
    ((oppositeObjectProperty_mk _ _).2 ((hA ((isSuspension_op_iff hC).1 hd)).1 ha)) fun a ha ↦ ?_
  · obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    rw [oppositeObjectProperty_mk] at hx ⊢
    exact (hA ((isSuspension_op_iff hC).1 hs)).2 hx
  · obtain ⟨a, rfl⟩ := SSet.opObjEquiv.symm.surjective a
    exact subsingleton_hom_op_iff.2 (hw a ((oppositeObjectProperty_mk _ _).1 ha))

end HigherAlgebra.Stable
