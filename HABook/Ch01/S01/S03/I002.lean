module

public import HASpec.Ch01.S01.S03.I002
import HigherAlgebra.Stable.FullSubcategory

public section

open CategoryTheory HigherToposTheory HigherAlgebra.Stable

universe u

namespace HABook

private theorem isClosedUnderIsomorphisms_iff {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) : P.IsClosedUnderIsomorphisms ↔
      ∀ x y, Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) →
        P (SSet.HomotopyCategory.mk x) → P (SSet.HomotopyCategory.mk y) :=
  ⟨fun _ _ _ ⟨i⟩ => P.prop_of_iso i, fun h => ⟨fun i => h _ _ ⟨i⟩⟩⟩

/-- Higher Algebra, Definition 1.1.3.2. A full subcategory that contains a zero object and is closed
under fibers and cofibers is stable. One fiber and one cofiber for each edge are enough. -/
theorem stableSubcategory : HASpec.stableSubcategory.{u} := by
  intro C _ P hC
  simp only [mem_fullSubcategory_obj_zero, ← isClosedUnderIsomorphisms_iff]
  exact ⟨fun hz hf hc => ⟨fullSubcategory_quasicategory P,
      IsStable.fullSubcategory_of_isClosed hC hz hf hc⟩,
    fun hz => ⟨isClosedUnderFibers_iff (IsStable.hasFiber hC) hz,
      isClosedUnderCofibers_iff (IsStable.hasCofiber hC) hz⟩,
    IsStable.fullSubcategory hC⟩

end HABook
