module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import HigherAlgebra.SimplexCategory.CodimensionOne

/-!
# Surjections that lower the dimension

A surjective monotone map `⦋n + 1⦌ ⟶ ⦋k⦌` with `k < n + 1` takes some value twice, so it factors
through a degeneracy `σ i`. It follows that it stays surjective after composition with the face
`δ i.succ`.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherAlgebra.SimplexCategory

variable {n k : ℕ}

/-- A surjection `⦋n + 1⦌ ⟶ ⦋k⦌` with `k < n + 1` is a degeneracy followed by a surjection. -/
theorem exists_eq_σ_comp_of_surjective (α : ⦋n + 1⦌ ⟶ ⦋k⦌)
    (hα : Function.Surjective α.toOrderHom) (hk : k < n + 1) :
    ∃ (i : Fin (n + 1)) (α' : ⦋n⦌ ⟶ ⦋k⦌), Function.Surjective α'.toOrderHom ∧
      α = SimplexCategory.σ i ≫ α' := by
  obtain ⟨i, α', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective α fun h => by
    have := Fintype.card_le_of_injective _ h
    simp only [SimplexCategory.len_mk, Fintype.card_fin] at this
    lia
  exact ⟨i, α', Function.Surjective.of_comp (g := (SimplexCategory.σ i).toOrderHom) hα, rfl⟩

/-- A surjection `⦋n + 1⦌ ⟶ ⦋k⦌` with `k < n + 1` stays surjective after composition with a face
of positive index. -/
theorem exists_surjective_δ_succ_comp (α : ⦋n + 1⦌ ⟶ ⦋k⦌)
    (hα : Function.Surjective α.toOrderHom) (hk : k < n + 1) :
    ∃ i : Fin (n + 1), Function.Surjective (SimplexCategory.δ i.succ ≫ α).toOrderHom := by
  obtain ⟨i, α', h, rfl⟩ := exists_eq_σ_comp_of_surjective α hα hk
  exact ⟨i, by rwa [SimplexCategory.δ_comp_σ_succ_assoc]⟩

/-- A map `⦋n⦌ ⟶ ⦋n + 1⦌` is the face `δ i` exactly when it is injective and omits the value
`i`. -/
theorem injective_and_notMem_range_iff_eq_δ (i : Fin (n + 2)) (γ : ⦋n⦌ ⟶ ⦋n + 1⦌) :
    (Function.Injective γ.toOrderHom ∧ i ∉ Set.range γ.toOrderHom) ↔ γ = SimplexCategory.δ i := by
  constructor
  · rintro ⟨h, hi⟩
    let f : Fin (n + 1) ↪o Fin (n + 2) :=
      OrderEmbedding.ofStrictMono γ.toOrderHom (γ.toOrderHom.monotone.strictMono_of_injective h)
    have hf : f = i.succAboveOrderEmb := (notMem_range_iff_eq_succAboveOrderEmb i f).1 hi
    ext x : 3
    exact DFunLike.congr_fun hf x
  · rintro rfl
    exact ⟨SimplexCategory.mono_iff_injective.1 inferInstance,
      (notMem_range_iff_eq_succAboveOrderEmb i i.succAboveOrderEmb).2 rfl⟩

end HigherAlgebra.SimplexCategory
