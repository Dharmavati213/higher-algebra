module

public import HASpec.Ch01.S02.S03.I023
import HigherAlgebra.DoldKan.AlexanderWhitney.Order
import HigherAlgebra.DoldKan.QuasiInverse
import Mathlib.CategoryTheory.Monoidal.Preadditive

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.DoldKan HigherAlgebra.MultiAdditive

universe v v' u u'

namespace HABook

/-- The only monotone permutation of `Fin n` is the identity. -/
private lemma not_monotone_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : σ ≠ 1) :
    ¬ Monotone σ := fun hσ => h <| Equiv.ext <| congrFun <|
  ((hσ.strictMono_of_injective σ.injective).range_inj_of_wellFoundedLT strictMono_id).1 (by simp)

/-- The tensor product as a functor of two variables is multi-additive. -/
private lemma isMultiAdditive_tensor : IsMultiAdditive (J := Fin 2)
    (A := fun _ => ModuleCat.{0} ℤ) (Functor.prod' (Pi.eval _ 0) (Pi.eval _ 1) ⋙
      MonoidalCategory.tensor (ModuleCat.{0} ℤ)) := by
  intro X Y f i g g'
  fin_cases i
  · exact MonoidalPreadditive.add_tensor (C := ModuleCat ℤ) g g' (f 1)
  · exact MonoidalPreadditive.tensor_add (C := ModuleCat ℤ) (f 0) g g'

/-- Higher Algebra, Remark 1.2.3.23. The maps for two different orders of the variables
agree only for the zero functor. -/
theorem alexanderWhitneyOrder : HASpec.alexanderWhitneyOrder.{v, v', u, u'} := by
  refine ⟨?_, fun i X => ?_, fun h => ?_⟩
  · intro n A _ _ _ _ B _ _ _ _ σ G hG F _ δ δσ T ι h₁ h₂ h₃ Tσ ισ h₁' h₂' h₃' N e NB eB
    have hG : IsMultiAdditive G := (isMultiAdditive_iff_preservesFiniteCoproducts G).2 hG
    let t : NatTotalComplexData (Pi.comap A σ ⋙ G) T := ⟨ι, fun K m => (h₁ K m).some, h₂, h₃⟩
    let t' : NatTotalComplexData G Tσ := ⟨ισ, fun K m => (h₁' K m).some, h₂', h₃'⟩
    refine ⟨fun i => Normalization.projection (e i), Normalization.projection eB,
      fun i => Normalization.ofQuasiInverse_r_f (e i), Normalization.ofQuasiInverse_r_f eB,
      fun K => (t.iso (t'.reindex σ)).app K,
      fun K m p hp => (t.ι_iso_hom_app_f (t'.reindex σ) K m p hp).trans (t'.reindex_ι σ K m p hp),
      alexanderWhitney (hG.comap_comp σ) t, fun X => alexanderWhitney hG t' fun i => X (σ i),
      fun X => normalizedAlexanderWhitney (hG.comap_comp σ) t
        (fun i => Normalization.ofQuasiInverse (e i) (X i)) (Normalization.ofQuasiInverse eB _),
      fun X => normalizedAlexanderWhitney hG t'
        (fun i => Normalization.ofQuasiInverse (e (σ i)) (X (σ i)))
        (Normalization.ofQuasiInverse eB _),
      fun X m => alexanderWhitney_f_eq_sum (hG.comap_comp σ) t X m _
        fun _ => Finset.Nat.mem_antidiagonalTuple,
      fun X m => alexanderWhitney_f_eq_sum hG t' _ m _ fun _ => Finset.Nat.mem_antidiagonalTuple,
      fun X => r_comp_normalizedAlexanderWhitney (hG.comap_comp σ) t _ _,
      fun X => r_comp_normalizedAlexanderWhitney hG t' _ _, fun hσ => ⟨?_, ?_⟩⟩
    · exact forall_alexanderWhitney_comp_iso_reindex_eq_iff σ hG t t' (not_monotone_of_ne_one hσ)
    · exact forall_normalizedAlexanderWhitney_comp_iso_reindex_eq_iff σ hG t t'
        (not_monotone_of_ne_one hσ) (fun i => Normalization.ofQuasiInverse (e i))
        (Normalization.ofQuasiInverse eB)
  · convert isMultiAdditive_tensor.preservesFiniteCoproducts i X using 5
    split_ifs with h
    · subst h; rfl
    · rfl
  · have h : IsZero (ModuleCat.of ℤ ℤ) := h.of_iso
      (MonoidalCategory.leftUnitor (C := ModuleCat ℤ) (ModuleCat.of ℤ ℤ)).symm
    have h := (ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of ℤ ℤ)).1 h
    exact absurd (h.elim (0 : ℤ) (1 : ℤ)) (by decide)

end HABook
