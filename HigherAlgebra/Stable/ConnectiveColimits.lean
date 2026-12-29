module

public import HigherAlgebra.Limits.TruncatedEdgesAndColimits
public import HigherAlgebra.Stable.FiberSequences
public import HigherAlgebra.Stable.TStructure
import HigherAlgebra.Pointed.ZeroMorphism
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.HeartNerve
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter6.SlicePullbacks
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms

/-!
# Colimits of objects in the left class of a t-structure

Let `C` be a stable ∞-category with a t-structure `(P, Q)`, and let `g` be a colimit cone with values
in `P` whose base has a vertex `k₀` to which each vertex has an edge. Then the fiber of the edge from
the value at `k₀` to the colimit lies in `P`. For the proof, take a map from the fiber to an object
of `Q`. It is zero, by the lifting criterion for maps into the values of the cone.

The file also gives the two exactness properties of a fiber sequence for homotopy classes of maps.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory
open HigherToposTheory.ToposShape (opHomEquiv opHomEquiv_homMk opHomEquiv_comp)
open LeanFormalizations.Quasicategories (IsZero IsFinal exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- In a fiber sequence `a ⟶ x ⟶ b`, a map to `x` whose composite with `x ⟶ b` is zero factors
through `a`. -/
theorem HasFiberSequence.exists_comp_homMk {a x b t z : C _⦋0⦌} {f : Edge a x} {g : Edge x b}
    (h : HasFiberSequence f g) (φ : mk t ⟶ mk x) (hz : IsZero C z) (p : mk t ⟶ mk z)
    (q : mk z ⟶ mk b) (hφ : φ ≫ homMk g = p ≫ q) : ∃ χ : mk t ⟶ mk a, χ ≫ homMk f = φ := by
  obtain ⟨σ, z', p', q', hσ, hs⟩ := h
  have hz' : IsZero C z' := hs.corners.2.2.1 ▸ hσ.1
  obtain ⟨i⟩ := nonempty_iso_of_isZero hz hz'
  obtain ⟨χ, hχ, -⟩ := hσ.2.exists_hom hs.left hs.top hs.bottom hs.right φ (p ≫ i.hom) (by
    rw [hφ, Category.assoc, hom_ext_of_isZero_left hz (i.hom ≫ homMk q') q])
  exact ⟨χ, hχ⟩

/-- In a fiber sequence `a ⟶ x ⟶ b` in a stable quasicategory, a map from `x` whose composite with
`a ⟶ x` is zero factors through `b`. -/
theorem HasFiberSequence.exists_homMk_comp (hC : IsStable C) {a x b t z : C _⦋0⦌} {f : Edge a x}
    {g : Edge x b} (h : HasFiberSequence f g) (φ : mk x ⟶ mk t) (hz : IsZero C z)
    (p : mk a ⟶ mk z) (q : mk z ⟶ mk t) (hφ : homMk f ≫ φ = p ≫ q) :
    ∃ χ : mk b ⟶ mk t, homMk g ≫ χ = φ := by
  have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨χ, hχ⟩ := (h.op hC).exists_comp_homMk (opHomEquiv x t φ) ((isZero_op_iff z).2 hz)
    (opHomEquiv z t q) (opHomEquiv a z p) (by
      rw [← opHomEquiv_homMk, ← opHomEquiv_comp, hφ, opHomEquiv_comp])
  refine ⟨(opHomEquiv b t).symm χ, (opHomEquiv x t).injective ?_⟩
  rw [opHomEquiv_comp, Equiv.apply_symm_apply, opHomEquiv_homMk, hχ]

variable {P Q : ObjectProperty C.HomotopyCategory}

private theorem IsTStructure.isTruncatedKanMap_edgePostcompose (hC : IsStable C)
    (h : IsTStructure P Q) {x o b : C _⦋0⦌} (hx : P (mk x)) (ho : IsZero C o) (hb : Q (mk b))
    (q : Edge o b) : IsTruncatedKanMap (-1) (edgePostcompose x q) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x o
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x b
  refine isTruncatedKanMap_neg_one_of_isHomotopyTruncated ?_ ?_ _
  · simpa only [IsHomotopyTruncated, le_refl, ite_eq_left] using
      (isWeaklyContractible_iff_shared _).2
        (isWeaklyContractible_rightMappingSpace_of_isFinal x ho.2)
  · exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x b).hom) 0).1
      ((isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber 0 _ _).2
        (h.isHomotopyTruncated_zero hC hx hb))

/-- Let `a ⟶ x ⟶ y` be a fiber sequence with `x` in the left class `P` of a t-structure. If a map
from `y` to an object of the right class `Q` is zero as soon as its composite with `x ⟶ y` is zero,
then `a` lies in `P`. -/
theorem IsTStructure.left_of_forall_comp_eq_zero (hC : IsStable C) (h : IsTStructure P Q)
    {a x y o : C _⦋0⦌} (ho : IsZero C o) {f : Edge a x} {p : Edge x y} (hf : HasFiberSequence f p)
    (hx : P (mk x)) (H : ∀ (b : C _⦋0⦌), Q (mk b) → ∀ (φ : mk y ⟶ mk b) (r : Edge x o)
      (q : Edge o b), homMk p ≫ φ = homMk r ≫ homMk q →
        ∃ m : mk y ⟶ mk o, m ≫ homMk q = φ) : P (mk a) := by
  have hp := h.isTruncationPair_add_one hC 0
  rw [shift_zero hC h.2.1, zero_add] at hp
  obtain ⟨Z, k, hk, hZ⟩ := hf.exists_rotate hC
  obtain ⟨S, l, hl, hS⟩ := hk.exists_rotate hC
  refine (hZ.shift_one_iff hC h.1).1 ((hp.left_iff hC).2 fun b hb ↦ ?_)
  have hSb : Subsingleton (mk S ⟶ mk b) :=
    hp.subsingleton_hom ((hS.shift_one_iff hC h.1).2 hx) hb
  obtain ⟨q⟩ := nonempty_edge_of_isZero_left ho b
  obtain ⟨r⟩ := nonempty_edge_of_isZero_right ho S
  suffices key : ∀ φ : mk Z ⟶ mk b, φ = homMk l ≫ homMk r ≫ homMk q from
    ⟨fun φ ψ ↦ (key φ).trans (key ψ).symm⟩
  intro φ
  obtain ⟨r₁⟩ := nonempty_edge_of_isZero_right ho x
  obtain ⟨v⟩ := nonempty_edge_of_isZero_left ho Z
  have h₀ : homMk p ≫ homMk k ≫ φ = homMk r₁ ≫ homMk q :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ)
      (hk.homMk_comp_homMk ho (homMk r₁) (homMk v)))).trans ((Category.assoc _ _ _).trans
        (congrArg _ (hom_ext_of_isZero_left ho _ _)))
  obtain ⟨m, hm⟩ := H b hb (homMk k ≫ φ) r₁ q h₀
  obtain ⟨χ, rfl⟩ := hl.exists_homMk_comp hC φ ho m (homMk q) hm.symm
  rw [Subsingleton.elim χ (homMk r ≫ homMk q)]

/-- The left class of a t-structure contains the fiber of an edge that has a section, if it contains
the source of the edge. -/
theorem IsTStructure.left_of_section (hC : IsStable C) (h : IsTStructure P Q) {a x y : C _⦋0⦌}
    {f : Edge a x} {p : Edge x y} (hf : HasFiberSequence f p) (hx : P (mk x)) (s : mk y ⟶ mk x)
    (hs : s ≫ homMk p = 𝟙 _) : P (mk a) := by
  obtain ⟨o, ho⟩ := hC.1
  refine h.left_of_forall_comp_eq_zero hC ho hf hx fun b _ φ r q hφ ↦ ⟨s ≫ homMk r, ?_⟩
  rw [Category.assoc, ← hφ, ← Category.assoc, hs, Category.id_comp]

/-- Let `g` be a colimit cone with values in the left class `P` of a t-structure, and let `k₀` be a
vertex of the base to which each vertex has an edge. Then the fiber of the edge from the value at
`k₀` to the colimit lies in `P`. -/
theorem IsTStructure.left_of_isColimitDiagram (hC : IsStable C) (h : IsTStructure P Q)
    {K : SSet.{u}} (g : simplicialRightCone K ⟶ C) (hg : IsColimitDiagram g) (k₀ : K _⦋0⦌)
    (hk₀ : ∀ k, Nonempty (Edge k k₀)) (hP : ∀ k, P (mk (coneValue g k)))
    (e : Edge ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k₀)
      ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
    {F : C _⦋0⦌} {f : Edge F (coneValue g k₀)} (hf : HasFiberSequence f (e.map g)) :
    P (mk F) := by
  obtain ⟨o, ho⟩ := hC.1
  refine h.left_of_forall_comp_eq_zero hC ho hf (hP k₀) fun b hb φ r q hφ ↦ ?_
  obtain ⟨φ, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  exact exists_comp_eq_of_coneValue g hg k₀ hk₀ q
    (fun k ↦ h.isTruncatedKanMap_edgePostcompose hC (hP k) ho hb q) e φ (homMk r) hφ.symm

end HigherAlgebra.Stable
