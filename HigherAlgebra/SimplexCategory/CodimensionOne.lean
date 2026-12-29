module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.Set.Card

/-!
# Faces and degeneracies between consecutive simplices

A strictly increasing map `Fin (n + 1) → Fin (n + 2)` is determined by the one value that it
omits. A surjective monotone map `Fin (n + 2) → Fin (n + 1)` is determined by the one value that it
takes twice. These are the usual descriptions of the elementary faces and degeneracies.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherAlgebra.SimplexCategory

/-- An order embedding of `Fin (n + 1)` in `Fin (n + 2)` omits the value `i` exactly when it is
`i.succAboveOrderEmb`. -/
theorem notMem_range_iff_eq_succAboveOrderEmb {n : ℕ} (i : Fin (n + 2))
    (f : Fin (n + 1) ↪o Fin (n + 2)) :
    i ∉ Set.range f ↔ f = i.succAboveOrderEmb := by
  constructor
  · intro h
    rw [← OrderEmbedding.range_inj_of_wellFoundedLT, Fin.range_succAboveOrderEmb]
    refine Set.eq_of_subset_of_ncard_le (by simpa using h) ?_ (Set.toFinite _)
    rw [Set.ncard_range_of_injective f.injective, Set.ncard_compl]
    simp
  · rintro rfl
    simp

/-- A map `⦋n + 1⦌ ⟶ ⦋n⦌` is the degeneracy `σ i` exactly when it is surjective and takes the
value `i` at `i` and at `i + 1`. -/
theorem surjective_and_eq_iff_eq_σ {n : ℕ} (i : Fin (n + 1)) (α : ⦋n + 1⦌ ⟶ ⦋n⦌) :
    (Function.Surjective α.toOrderHom ∧
      α.toOrderHom i.castSucc = i ∧ α.toOrderHom i.succ = i) ↔ α = SimplexCategory.σ i := by
  constructor
  · rintro ⟨h, h1, h2⟩
    have := SimplexCategory.epi_iff_surjective.2 h
    obtain ⟨j, rfl⟩ := SimplexCategory.eq_σ_of_epi α
    congr 1
    change j.predAbove i.castSucc = i at h1
    change j.predAbove i.succ = i at h2
    grind [Fin.predAbove, Fin.coe_castPred]
  · rintro rfl
    exact ⟨SimplexCategory.epi_iff_surjective.1 inferInstance, Fin.predAbove_castSucc_self i,
      Fin.predAbove_succ_self i⟩

end HigherAlgebra.SimplexCategory
