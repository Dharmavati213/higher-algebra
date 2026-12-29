module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicTopology.MooreComplex
import HigherToposTheory.Chapter4.DoldKanMappingFibers

/-!
# Normalized simplices of a simplicial abelian group

A simplex of positive degree in a simplicial abelian group is called normalized here if its faces
of positive index vanish. These simplices are the elements of Mathlib's normalized Moore complex.
So a map is surjective on normalized Moore complexes in a positive degree exactly when it is
surjective on normalized simplices.
-/

public section

open CategoryTheory Opposite AlgebraicTopology HigherToposTheory.DoldKanMappingFibers
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialAbelian

/-- A map of simplicial abelian groups is surjective on normalized Moore complexes in degree
`n + 1` exactly when every simplex with vanishing faces of positive index is the image of such a
simplex. -/
theorem normalizedMooreComplex_map_surjective_iff {X Y : SimplicialObject AddCommGrpCat.{u}}
    (f : X ⟶ Y) (n : ℕ) :
    Function.Surjective (((normalizedMooreComplex AddCommGrpCat.{u}).map f).f (n + 1)) ↔
      ∀ b : Y _⦋n + 1⦌, (∀ i : Fin (n + 1), Y.δ i.succ b = 0) →
        ∃ a : X _⦋n + 1⦌, (∀ i : Fin (n + 1), X.δ i.succ a = 0) ∧ f.app (op ⦋n + 1⦌) a = b := by
  have hr (Z : SimplicialObject AddCommGrpCat.{u}) (z : Z _⦋n + 1⦌) :
      (∀ i : Fin (n + 1), Z.δ i.succ z = 0) ↔
        z ∈ Set.range (NormalizedMooreComplex.objX Z (n + 1)).arrow := by
    rw [range_objX_arrow, SetLike.mem_coe, mem_positiveFaceKernel]
  have hm := normalizedMooreComplex_map_f_arrow_apply f (n + 1)
  simp only [hr]
  constructor
  · rintro h _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := h y
    exact ⟨_, ⟨x, rfl⟩, (hm x).symm⟩
  · intro h y
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h _ ⟨y, rfl⟩
    exact ⟨x, objX_arrow_injective Y (n + 1) ((hm x).trans hx)⟩

end HigherAlgebra.SimplicialAbelian
