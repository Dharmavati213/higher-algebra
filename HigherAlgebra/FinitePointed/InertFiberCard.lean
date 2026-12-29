module

public import HigherAlgebra.FinitePointed.Fiber
public import HigherAlgebra.Operad.Examples
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Classes of maps given by the number of elements in fibers

A map of finite pointed sets is inert exactly when the fiber over each element other than the base
point has one element (`FinitePointed.isInert_iff_card_fiber`). It has at most one preimage for each
ordinary element exactly when each of these fibers has at most one element
(`FinitePointed.atMostOnePreimage_iff_card_fiber`).
-/

public section

open CategoryTheory

universe w

namespace HigherAlgebra

namespace FinitePointed

/-- A map is inert exactly when the fiber over each element other than the base point has one
element. -/
theorem isInert_iff_card_fiber {S T : FinitePointed.{w}} (f : S ⟶ T) :
    IsInert f ↔ ∀ j, Nat.card (Fiber f j) = 1 := by
  simp only [Nat.card_eq_one_iff_exists]
  refine forall_congr' fun j ↦ ⟨fun ⟨x, hx, ux⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨some i.1, i.2, fun x hx ↦ ?_⟩⟩
  · cases x with
    | none => exact absurd (f.map_point.symm.trans hx) (Option.some_ne_none _).symm
    | some i => exact ⟨⟨i, hx⟩, fun i' ↦ Subtype.ext (Option.some.inj (ux _ i'.2))⟩
  · cases x with
    | none => exact absurd (f.map_point.symm.trans hx) (Option.some_ne_none _).symm
    | some i' => exact congrArg (fun i : Fiber f j ↦ some i.1) (hi ⟨i', hx⟩)

/-- A map has at most one preimage for each ordinary element exactly when the fiber over each
element other than the base point has at most one element. -/
theorem atMostOnePreimage_iff_card_fiber {S T : FinitePointed.{w}} (f : S ⟶ T) :
    atMostOnePreimage f ↔ ∀ j, Nat.card (Fiber f j) ≤ 1 := by
  simp only [Finite.card_le_one_iff_subsingleton]
  constructor
  · exact fun h j ↦ ⟨fun i i' ↦ Subtype.ext (Option.some.inj (h j _ _ i.2 i'.2))⟩
  · intro h j x y hx hy
    cases x with
    | none => exact absurd (f.map_point.symm.trans hx) (Option.some_ne_none _).symm
    | some i => cases y with
      | none => exact absurd (f.map_point.symm.trans hy) (Option.some_ne_none _).symm
      | some i' => exact congrArg (fun i : Fiber f j ↦ some i.1) ((h j).elim ⟨i, hx⟩ ⟨i', hy⟩)

end FinitePointed

end HigherAlgebra
