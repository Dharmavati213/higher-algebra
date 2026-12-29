module

public import HASpec.Ch01.S02.S03.I021
import HigherAlgebra.Homology.MultiAdditiveTotal
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.MultiAdditive

universe v v' u u'

namespace HABook

/-- Higher Algebra, Remark 1.2.3.21. A multi-additive functor extends to chain complexes by the
total complex. -/
theorem multiAdditiveComplexes : HASpec.multiAdditiveComplexes.{v, v', u, u'} := by
  intro n A _ _ _ B _ _ _ F hF
  have h : IsMultiAdditive F := (isMultiAdditive_iff_preservesFiniteCoproducts F).2 hF
  refine ⟨fun K hK p ⟨i, hi⟩ => h.isZero_obj _ i (hK i _ hi), finite_setOf_nonneg_sum_eq, ?_, ?_⟩
  · intro δ
    have (m : ℕ) : Finite {p : Fin n → ℕ // ∑ i, p i = m} := by
      have hm : {p : Fin n → ℕ | ∑ i, p i = m}.Finite :=
        (finite_setOf_nonneg_sum_eq m).subset fun p hp => And.intro (fun _ => Nat.zero_le _) hp
      exact hm.to_subtype
    have hs₁ : (-1 : ℤ) ^ 1 = -1 := pow_one _
    have key := nonempty_totalComplexData_iff (s := fun r : ℕ => (-1) ^ r) h hs₁ (pow_add _)
    refine ⟨total h hs₁ (pow_add _),
      (isMultiAdditive_total h hs₁ (pow_add _)).preservesFiniteCoproducts, fun T => ?_⟩
    refine Iff.trans ⟨?_, ?_⟩ (key T)
    · exact fun ⟨ι, h₁, h₂, h₃⟩ => ⟨⟨ι, fun K m => (h₁ K m).some, h₂, h₃⟩⟩
    · exact fun ⟨t⟩ => ⟨t.ι, fun K m => ⟨t.isColimit K m⟩, t.ι_d, t.ι_map⟩
  · intro _ δ
    let s : ℤ → ℤ := fun r => r.negOnePow
    have hs₁ : s 1 = -1 := by simp [s]
    have hs (a b : ℤ) : s (a + b) = s a * s b := by simp [s, Int.negOnePow_add]
    have hsum {p : Fin n → ℤ} {m : ℤ} (hp : ∑ i, p i = m + 1) (i : Fin n) :
        ∑ j, lowerDegree p i j = m := (sum_lowerDegree_eq_iff hp i).2 (sub_add_cancel _ _)
    refine ⟨total h hs₁ hs, (isMultiAdditive_total h hs₁ hs).preservesFiniteCoproducts,
      fun T => Iff.trans ⟨?_, ?_⟩ (nonempty_totalComplexData_iff h hs₁ hs T)⟩
    · refine fun ⟨ι, h₁, h₂, h₃⟩ => ⟨⟨ι, fun K m => (h₁ K m).some, fun K m p hp => ?_, h₃⟩⟩
      refine (h₂ K m p hp).trans (Finset.sum_congr rfl fun i _ => ?_)
      exact Eq.symm ((dite_eq_left (hsum hp i)).trans rfl)
    · refine fun ⟨t⟩ => ⟨t.ι, fun K m => ⟨t.isColimit K m⟩, fun K m p hp => ?_, t.ι_map⟩
      exact (t.ι_d K m p hp).trans
        (Finset.sum_congr rfl fun i _ => dite_eq_left (hsum hp i))

end HABook
