module

public import HigherAlgebra.Homology.StrictSupport
public import Mathlib.Algebra.Homology.Embedding.Boundary

/-!
# Chain complexes indexed by the integers

A chain complex indexed by the integers is determined by its terms and by the differentials from
degree `n` to degree `n - 1`, and every family of such differentials with composites zero occurs.
A chain map is a family of maps which commutes with these differentials.

The file also records the embeddings of the natural numbers in the integers whose images are the
degrees at least `n` and the degrees at most `n`. A complex has strict support in one of these
images exactly when it vanishes in the other degrees.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

namespace HigherAlgebra.Homology

variable (C : Type*) [Category* C] [HasZeroMorphisms C]

section Components

/-- A chain complex amounts to objects `X n` and maps `d n : X n ⟶ X (n - 1)` for all integers
`n`, such that `d n` followed by `d (n - 1)` is zero. -/
theorem chainComplex_bijective_components :
    Function.Bijective (fun K : ChainComplex C ℤ =>
      (⟨⟨K.X, fun n => K.d n (n - 1)⟩, fun _ => K.d_comp_d _ _ _⟩ :
        {S : Σ X : ℤ → C, ∀ n, X n ⟶ X (n - 1) // ∀ n, S.2 n ≫ S.2 (n - 1) = 0})) := by
  constructor
  · rintro ⟨X, d, s, q⟩ ⟨X', d', s', q'⟩ h
    simp only [Subtype.mk.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    congr 1
    funext i j
    by_cases hij : (down ℤ).Rel i j
    · obtain rfl : j = i - 1 := by simp only [down_Rel] at hij; lia
      exact congrFun (eq_of_heq h) i
    · rw [s i j hij, s' i j hij]
  · rintro ⟨⟨X, d⟩, hd⟩
    refine ⟨{ X := X
              d := fun i j => if h : i - 1 = j then d i ≫ eqToHom (by rw [h]) else 0
              shape := fun i j h => dite_eq_right (fun h' => h (by simp only [down_Rel]; lia))
              d_comp_d' := ?_ }, by simp⟩
    intro i j k hij hjk
    obtain rfl : i - 1 = j := by simp only [down_Rel] at hij; lia
    obtain rfl : i - 1 - 1 = k := by simp only [down_Rel] at hjk; lia
    simpa using hd i

variable {C}

/-- A chain map amounts to maps in all degrees which commute with the differentials from degree
`n` to degree `n - 1`. -/
theorem chainComplexHom_bijective_components (K L : ChainComplex C ℤ) :
    Function.Bijective (fun f : K ⟶ L => (⟨f.f, fun _ => f.comm _ _⟩ :
      {g : ∀ n, K.X n ⟶ L.X n // ∀ n, g n ≫ L.d n (n - 1) = K.d n (n - 1) ≫ g (n - 1)})) := by
  refine ⟨fun f g h => ?_, fun ⟨g, hg⟩ => ⟨{ f := g, comm' := fun i j hij => ?_ }, rfl⟩⟩
  · ext n
    exact congrFun (congrArg Subtype.val h) n
  · obtain rfl : j = i - 1 := by simp only [down_Rel] at hij; lia
    exact hg i

end Components

/-- The embedding of `ℕ` in `ℤ` which sends `m` to `n + m`, for chain complexes. -/
def embeddingDownIntGE (n : ℤ) : (down ℕ).Embedding (down ℤ) := (embeddingUpIntGE n).op

/-- The index `m` is sent to the degree `n + m`. -/
@[simp]
theorem embeddingDownIntGE_f (n : ℤ) (m : ℕ) : (embeddingDownIntGE n).f m = n + m := rfl

instance (n : ℤ) : (embeddingDownIntGE n).IsTruncLE :=
  inferInstanceAs (embeddingUpIntGE n).op.IsTruncLE

/-- The only boundary index of `embeddingDownIntGE n` is zero. -/
theorem boundaryLE_embeddingDownIntGE_iff (n : ℤ) (m : ℕ) :
    (embeddingDownIntGE n).BoundaryLE m ↔ m = 0 :=
  boundaryGE_embeddingUpIntGE_iff n m

/-- The embedding of `ℕ` in `ℤ` which sends `m` to `n - m`. It sends the shape of cochain
complexes to the shape of chain complexes. -/
def embeddingDownIntLE (n : ℤ) : (up ℕ).Embedding (down ℤ) := (embeddingUpIntLE n).op

/-- The index `m` is sent to the degree `n - m`. -/
@[simp]
theorem embeddingDownIntLE_f (n : ℤ) (m : ℕ) : (embeddingDownIntLE n).f m = n - m := rfl

instance (n : ℤ) : (embeddingDownIntLE n).IsTruncGE :=
  inferInstanceAs (embeddingUpIntLE n).op.IsTruncGE

/-- The only boundary index of `embeddingDownIntLE n` is zero. -/
theorem boundaryGE_embeddingDownIntLE_iff (n : ℤ) (m : ℕ) :
    (embeddingDownIntLE n).BoundaryGE m ↔ m = 0 :=
  boundaryLE_embeddingUpIntLE_iff n m

/-- The chain complexes which vanish in the degrees below `n` are those with strict support in
the image of `embeddingDownIntGE n`. -/
theorem strictlySupported_embeddingDownIntGE (n : ℤ) :
    strictlySupported (embeddingDownIntGE n) C = fun K => ∀ k < n, IsZero (K.X k) := by
  ext K
  exact ⟨fun h k hk => h.isZero k ((notMem_range_embeddingUpIntGE_iff n k).2 hk),
    fun h => ⟨fun k hk => h k ((notMem_range_embeddingUpIntGE_iff n k).1 hk)⟩⟩

/-- The chain complexes which vanish in the degrees above `n` are those with strict support in
the image of `embeddingDownIntLE n`. -/
theorem strictlySupported_embeddingDownIntLE (n : ℤ) :
    strictlySupported (embeddingDownIntLE n) C = fun K => ∀ k > n, IsZero (K.X k) := by
  ext K
  exact ⟨fun h k hk => h.isZero k ((notMem_range_embeddingUpIntLE_iff n k).2 hk),
    fun h => ⟨fun k hk => h k ((notMem_range_embeddingUpIntLE_iff n k).1 hk)⟩⟩

end HigherAlgebra.Homology
