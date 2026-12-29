module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import HigherAlgebra.Homology.AbelianGroupComplex
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Truncations of complexes of abelian groups to nonnegative degrees

Let `C` be a chain complex of abelian groups indexed by the integers. Its truncation to nonnegative
degrees is a chain complex `T` indexed by the natural numbers. It agrees with `C` in positive
degrees, and in degree zero it is the group of cycles of `C`. We describe `T` by the properties of
its inclusion in `C`, and show that `T` is exact in the positive degrees in which `C` is exact.
-/

@[expose] public section

open CategoryTheory

universe v

namespace HigherAlgebra.Homology

variable {C : ChainComplex AddCommGrpCat.{v} ℤ} {T : ChainComplex AddCommGrpCat.{v} ℕ}

/-- The maps `i n : T.X n ⟶ C.X n` exhibit `T` as the truncation of `C` to nonnegative degrees. -/
structure IsNonnegativeTruncation (i : ∀ n : ℕ, T.X n ⟶ C.X n) : Prop where
  /-- The inclusion commutes with the differentials. -/
  comm (n : ℕ) (x : T.X (n + 1)) : i n (T.d (n + 1) n x) = C.d (n + 1 : ℕ) n (i (n + 1) x)
  /-- The inclusion is bijective in positive degrees. -/
  bijective (n : ℕ) (hn : 0 < n) : Function.Bijective (i n)
  /-- The inclusion is injective in degree zero. -/
  injective_zero : Function.Injective (i 0)
  /-- The image in degree zero consists of the cycles. -/
  exists_eq_iff (y : C.X (0 : ℕ)) : (∃ x, i 0 x = y) ↔ C.d (0 : ℕ) (-1) y = 0

namespace IsNonnegativeTruncation

variable {i : ∀ n : ℕ, T.X n ⟶ C.X n} (h : IsNonnegativeTruncation i)

include h

/-- The inclusion of the truncation is injective in every degree. -/
theorem injective (n : ℕ) : Function.Injective (i n) := by
  obtain rfl | hn := n.eq_zero_or_pos
  exacts [h.injective_zero, (h.bijective n hn).1]

/-- An element of the truncation is a boundary exactly when it is a boundary in the complex. -/
theorem exists_d_eq_iff (n : ℕ) (x : T.X n) :
    (∃ y, T.d (n + 1) n y = x) ↔ ∃ y, C.d (n + 1 : ℕ) n y = i n x := by
  refine (exists_congr fun y => ?_).trans (h.bijective (n + 1) n.succ_pos).2.exists.symm
  rw [← h.comm, (h.injective n).eq_iff]

/-- The truncation is exact in the positive degrees in which the complex is exact. -/
theorem exactAt (n : ℕ) (hC : C.ExactAt (n + 1 : ℕ)) : T.ExactAt (n + 1) := by
  refine exactAt_of_forall_exists (n + 2) (n + 1) n (by simp) (by simp) fun x hx => ?_
  rw [C.exactAt_iff' (n + 2 : ℕ) (n + 1 : ℕ) n (by simp; lia) (by simp),
    ShortComplex.ab_exact_iff] at hC
  exact (h.exists_d_eq_iff (n + 1) x).2
    (hC _ ((h.comm n x).symm.trans ((congrArg (i n) hx).trans (map_zero _))))

end IsNonnegativeTruncation

end HigherAlgebra.Homology
