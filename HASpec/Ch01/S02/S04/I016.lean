module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.Real.Lemmas

/-- Higher Algebra, Lemma 1.2.4.16 (p. 74). Let `S` be a subset of the open interval `(0, 1)` with
at most `n` elements. The sequences `0 ≤ y₁ ≤ ... ≤ yₙ ≤ 1` of real numbers whose set of terms
contains `S` form a contractible space.

A sequence is a monotone function `y : Fin n → ℝ` with values in `[0, 1]`. The space has the
subspace topology of the real `n`-space. For `n = 0` the set `S` is empty and the space is a
point. -/
@[expose] public def HASpec.orderedSequencesContractible : Prop :=
  ∀ (n : ℕ) (S : Set ℝ), S ⊆ Set.Ioo 0 1 → S.encard ≤ n →
    ContractibleSpace
      {y : Fin n → ℝ | Monotone y ∧ (∀ i, y i ∈ Set.Icc 0 1) ∧ S ⊆ Set.range y}
