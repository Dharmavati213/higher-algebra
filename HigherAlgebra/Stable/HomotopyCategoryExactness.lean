module

public import HigherAlgebra.Pointed.LoopFunctor
public import HigherAlgebra.Stable.FiberSequences
public import Mathlib.CategoryTheory.Preadditive.Basic
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.ShiftFunctors
import HigherAlgebra.Stable.TruncationSequence

/-!
# Fiber sequences in the homotopy category of a stable quasicategory

The homotopy category of a stable quasicategory is preadditive, and the loop functor induces an
equivalence of it. Let `a ⟶ x ⟶ b` be a fiber sequence. In the homotopy category, a map `t ⟶ x`
factors through `a ⟶ x` if its composite with `x ⟶ b` is zero, and a map `x ⟶ y` factors through
`x ⟶ b` if its composite with `a ⟶ x` is zero. The factorizations are not unique.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero exists_edge_of_homotopyCategory_hom)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- The homotopy category of a stable quasicategory has a preadditive structure. -/
theorem IsStable.nonempty_preadditive (hC : IsStable C) :
    Nonempty (Preadditive C.HomotopyCategory) := by
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  have h := hC.isEquivalence_mapHomotopyCategory_shiftFunctor hσ hτ 1
  rw [shiftFunctor, functorZPow_one] at h
  exact (hσ.hasFiniteProducts_and_nonempty_preadditive hC.1 hC.hasCofiber).2

/-- The loop functor of a stable quasicategory induces an equivalence on the homotopy category. -/
theorem IsStable.isEquivalence_mapHomotopyCategory_loopFunctor (hC : IsStable C)
    {τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hτ : IsLoopSection τ) :
    (mapHomotopyCategory (loopFunctor τ)).IsEquivalence := by
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  have h := isEquivalence_mapHomotopyCategory_functorZPow
    (hC.areHomotopic_loopFunctor_comp_suspension hσ hτ)
    (hC.areHomotopic_suspension_comp_loopFunctor hσ hτ) 1
  rwa [functorZPow_one] at h

namespace HasFiberSequence

variable {a x b t y : C _⦋0⦌} {f : Edge a x} {g : Edge x b}

/-- If the composite of a map `φ : t ⟶ x` with the second map of a fiber sequence factors through a
zero object, then `φ` factors through the first map. -/
private theorem exists_lift (h : HasFiberSequence f g) (φ : mk t ⟶ mk x) {z : C _⦋0⦌}
    (hz : IsZero C z) (p : mk t ⟶ mk z) (q : mk z ⟶ mk b) (e : φ ≫ homMk g = p ≫ q) :
    ∃ χ : mk t ⟶ mk a, χ ≫ homMk f = φ := by
  obtain ⟨σ, z', p', q', hσ, hs⟩ := h
  have hz' : IsZero C z' := hs.corners.2.2.1 ▸ hσ.1
  obtain ⟨i⟩ := nonempty_iso_of_isZero hz hz'
  obtain ⟨χ, hχ, -⟩ := hσ.2.exists_hom hs.left hs.top hs.bottom hs.right φ (p ≫ i.hom) (by
    rw [e, Category.assoc, hom_ext_of_isZero_left hz (i.hom ≫ homMk q') q])
  exact ⟨χ, hχ⟩

variable [HasZeroMorphisms C.HomotopyCategory]

/-- The composite of the two maps of a fiber sequence is zero. -/
theorem homMk_comp_homMk_eq_zero (h : HasFiberSequence f g) : homMk f ≫ homMk g = 0 := by
  obtain ⟨σ, z, p, q, hσ, hs⟩ := id h
  have hz : IsZero C z := hs.corners.2.2.1 ▸ hσ.1
  rw [h.homMk_comp_homMk hz (homMk p) (homMk q), (isZero_homotopyCategory hz).eq_of_tgt (homMk p) 0,
    zero_comp]

/-- A map `t ⟶ x` whose composite with the second map of a fiber sequence is zero factors through
the first map. -/
theorem exists_comp_homMk_eq (h : HasFiberSequence f g) {φ : mk t ⟶ mk x}
    (hφ : φ ≫ homMk g = 0) : ∃ χ : mk t ⟶ mk a, χ ≫ homMk f = φ := by
  obtain ⟨σ, z, p, q, hσ, hs⟩ := id h
  exact h.exists_lift φ (hs.corners.2.2.1 ▸ hσ.1) 0 (homMk q) (by rw [hφ, zero_comp])

/-- A map `x ⟶ y` whose composite with the first map of a fiber sequence is zero factors through
the second map. -/
theorem exists_homMk_comp_eq (hC : IsStable C) (h : HasFiberSequence f g) {φ : mk x ⟶ mk y}
    (hφ : homMk f ≫ φ = 0) : ∃ χ : mk b ⟶ mk y, homMk g ≫ χ = φ := by
  have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨z, hz⟩ := hC.1
  obtain ⟨p⟩ := nonempty_edge_of_isZero_right hz a
  obtain ⟨q⟩ := nonempty_edge_of_isZero_left hz y
  obtain ⟨e, rfl⟩ : ∃ e : Edge x y, homMk e = φ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨r, hr⟩ : ∃ r : Edge a y, homMk r = homMk p ≫ homMk q :=
    exists_edge_of_homotopyCategory_hom (homMk p ≫ homMk q)
  have h₀ : homMk f ≫ homMk e = homMk r := by
    rw [hφ, hr, (isZero_homotopyCategory hz).eq_of_tgt (homMk p) 0, zero_comp]
  obtain ⟨χ, hχ⟩ := (h.op hC).exists_lift (homMk (opEdge e)) ((isZero_op_iff z).2 hz)
    (homMk (opEdge q)) (homMk (opEdge p))
    ((homMk_opEdge_comp_iff.2 h₀).trans (homMk_opEdge_comp_iff.2 hr.symm).symm)
  obtain ⟨c, rfl⟩ : ∃ c : Edge (X := C.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm b),
      homMk c = χ := exists_edge_of_homotopyCategory_hom χ
  obtain ⟨c, rfl⟩ := opEdge_surjective c
  exact ⟨homMk c, homMk_opEdge_comp_iff.1 hχ⟩

end HasFiberSequence

end HigherAlgebra.Stable
