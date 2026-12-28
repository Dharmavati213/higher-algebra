module

public import LeanFormalizations.Quasicategories.InitialObjects
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Pointedness from an initial and a final object

An initial object receives an edge from a final object only if both are zero objects. The edge has
an inverse in the homotopy category. Finality is then transported along this isomorphism in the
quasicategory itself, because a terminal object of the homotopy category need not be final.
-/

public section

open CategoryTheory HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory]

/-- An initial vertex is a zero object if some edge goes to it from a final vertex. -/
theorem isZero_of_final_to_initial {i t : C _⦋0⦌} (hi : IsInitial C i) (ht : IsFinal C t)
    (e : C _⦋1⦌) (hs : C.δ 1 e = t) (hd : C.δ 0 e = i) : IsZero C i := by
  subst hs hd
  have ht' := (SimplicialMap.isHFinal_iff_isFinal _).2 ht
  obtain ⟨a⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hi).isInitial_homotopyCategory
  obtain ⟨b⟩ := ht'.isTerminal_homotopyCategory
  let ι : SSet.HomotopyCategory.mk (C.δ 1 e) ≅ SSet.HomotopyCategory.mk (C.δ 0 e) :=
    ⟨SSet.HomotopyCategory.homMk (SSet.Edge.mk (X := C) e rfl rfl), a.to _, b.hom_ext _ _,
      a.hom_ext _ _⟩
  exact ⟨hi, (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso ι).1 ht')⟩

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
    exact ⟨i, isZero_of_final_to_initial hi ht e hs hd⟩

end HigherAlgebra.Pointed
