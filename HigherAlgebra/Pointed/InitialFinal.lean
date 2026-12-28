module

public import LeanFormalizations.Quasicategories.InitialObjects
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Pointedness from an initial and a final object

An initial object receives an edge from a final object only if both are zero objects. The edge has
an inverse in the homotopy category. Initiality and finality in the quasicategory itself are then
transported along this isomorphism, because a terminal object of the homotopy category need not be
final.
-/

public section

open CategoryTheory HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory]

private theorem nonempty_homotopyCategoryIso {i t : C _⦋0⦌} (hi : IsInitial C i)
    (ht : IsFinal C t) (e : C _⦋1⦌) (hs : C.δ 1 e = t) (hd : C.δ 0 e = i) :
    Nonempty (SSet.HomotopyCategory.mk t ≅ SSet.HomotopyCategory.mk i) := by
  subst hs hd
  obtain ⟨a⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hi).isInitial_homotopyCategory
  obtain ⟨b⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  exact ⟨⟨SSet.HomotopyCategory.homMk (SSet.Edge.mk (X := C) e rfl rfl), a.to _, b.hom_ext _ _,
    a.hom_ext _ _⟩⟩

/-- In a quasicategory, an initial vertex is a zero object if some edge goes to it from a final
vertex. -/
theorem isZero_initial_of_final_to_initial {i t : C _⦋0⦌} (hi : IsInitial C i) (ht : IsFinal C t)
    (e : C _⦋1⦌) (hs : C.δ 1 e = t) (hd : C.δ 0 e = i) : IsZero C i := by
  obtain ⟨ι⟩ := nonempty_homotopyCategoryIso hi ht e hs hd
  exact ⟨hi, (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso ι).1
      ((SimplicialMap.isHFinal_iff_isFinal _).2 ht))⟩

/-- In a quasicategory, a final vertex is a zero object if some edge goes from it to an initial
vertex. -/
theorem isZero_final_of_final_to_initial {i t : C _⦋0⦌} (hi : IsInitial C i) (ht : IsFinal C t)
    (e : C _⦋1⦌) (hs : C.δ 1 e = t) (hd : C.δ 0 e = i) : IsZero C t := by
  obtain ⟨ι⟩ := nonempty_homotopyCategoryIso hi ht e hs hd
  exact ⟨(SimplicialMap.isHInitial_iff_isInitial _).1
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso ι).2
      ((SimplicialMap.isHInitial_iff_isInitial _).2 hi)), ht⟩

/-- A quasicategory is pointed exactly when it has an initial vertex, a final vertex and an edge
from the final one to the initial one. -/
theorem isPointed_iff_exists_final_to_initial (C : SSet.{u}) [C.Quasicategory] :
    IsPointed C ↔ ∃ i t : C _⦋0⦌, IsInitial C i ∧ IsFinal C t ∧
      ∃ e : C _⦋1⦌, C.δ 1 e = t ∧ C.δ 0 e = i := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, z, hz.1, hz.2, (SSet.Edge.id z).edge, (SSet.Edge.id z).src_eq,
      (SSet.Edge.id z).tgt_eq⟩
  · rintro ⟨i, t, hi, ht, e, hs, hd⟩
    exact ⟨i, isZero_initial_of_final_to_initial hi ht e hs hd⟩

end HigherAlgebra.Pointed
