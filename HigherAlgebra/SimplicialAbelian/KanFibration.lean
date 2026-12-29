module

public import HigherAlgebra.SimplicialAbelian.NormalizedSimplices
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import HigherToposTheory.Chapter4.DoldKanMappingFibers

/-!
# Kan fibrations of simplicial abelian groups

A map of simplicial abelian groups is a Kan fibration of simplicial sets exactly when it is
surjective on normalized Moore complexes in all positive degrees.

That the surjectivity implies the fibration property is proved in the `HigherToposTheory` library.
This file adds the converse. Let `f : A ⟶ B` be a Kan fibration and let `b` be a simplex of `B`
whose faces of positive index vanish. A lift of `b` which is zero on the horn of these faces is a
preimage of `b` whose faces of positive index vanish.
-/

public section

open CategoryTheory Opposite HomotopicalAlgebra AlgebraicTopology
open SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialAbelian

/-- The underlying simplicial set of a simplicial abelian group. -/
abbrev toSSet : SimplicialObject AddCommGrpCat.{u} ⥤ SSet.{u} :=
  (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{u})

variable {A B : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ B)

/-- Surjectivity in degree `n + 1` on the simplices whose faces of positive index vanish. -/
private def NormalizedSurjective (n : ℕ) : Prop :=
  ∀ b : B _⦋n + 1⦌, (∀ i : Fin (n + 1), B.δ i.succ b = 0) →
    ∃ a : A _⦋n + 1⦌, (∀ i : Fin (n + 1), A.δ i.succ a = 0) ∧ f.app (op ⦋n + 1⦌) a = b

private theorem normalizedSurjective_of_fibration [Fibration (toSSet.map f)] (n : ℕ) :
    NormalizedSurjective f n := by
  intro b hb
  let z : Δ[n] ⟶ toSSet.obj A := SSet.yonedaEquiv.symm (0 : A _⦋n⦌)
  have hz : SSet.horn.IsCompatible (i := (0 : Fin (n + 2))) (fun _ _ => z) := by
    obtain _ | n := n
    · simp
    · intro j k hj hk hjk
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]
      exact (map_zero (A.δ _).hom).trans (map_zero (A.δ _).hom).symm
  obtain ⟨φ, h₁, h₂⟩ := hz.exists_lift (toSSet.map f) (SSet.yonedaEquiv.symm b) (by
    intro j hj
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact (map_zero (f.app _).hom).trans (hb i).symm)
  refine ⟨SSet.yonedaEquiv φ, fun i => ?_, ?_⟩
  · refine (SSet.stdSimplex.yonedaEquiv_δ_comp φ i.succ).symm.trans ?_
    rw [h₁ _ (Fin.succ_ne_zero i), Equiv.apply_symm_apply]
  · refine (SSet.yonedaEquiv_comp φ (toSSet.map f)).symm.trans ?_
    rw [h₂, Equiv.apply_symm_apply]

/-- A map of simplicial abelian groups is a Kan fibration exactly when it is surjective on
normalized Moore complexes in all positive degrees. -/
theorem fibration_toSSet_map_iff :
    Fibration (toSSet.map f) ↔ ∀ n : ℕ, 0 < n →
      Function.Surjective (((normalizedMooreComplex AddCommGrpCat.{u}).map f).f n) := by
  refine ⟨fun h n hn => ?_, fun h => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (normalizedMooreComplex_map_surjective_iff f n).2 (normalizedSurjective_of_fibration f n)
  · exact HigherToposTheory.DoldKanMappingFibers.fibration_of_surjective_normalizedMooreComplex_map
      f fun n => h _ n.succ_pos

end HigherAlgebra.SimplicialAbelian
