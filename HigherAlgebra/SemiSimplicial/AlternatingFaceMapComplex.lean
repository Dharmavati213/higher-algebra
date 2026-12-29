module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory

/-!
# The alternating face map complex of a semisimplicial object

The alternating sum of the faces is a differential for every semisimplicial object of a
preadditive category. Degeneracies are not needed. The proof is the usual cancellation in a double
sum. It is stated first for two families of maps that satisfy the simplicial identity for faces.

For a simplicial object, the complex of its underlying semisimplicial object is Mathlib's
`alternatingFaceMapComplex`.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe v u

namespace HigherAlgebra.SemiSimplicial

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- If two families of maps satisfy the simplicial identity for faces, then the composite of their
alternating sums is zero. -/
theorem alternatingSum_comp_alternatingSum {P Q R : C} {n : ℕ} (d : Fin (n + 3) → (P ⟶ Q))
    (d' : Fin (n + 2) → (Q ⟶ R))
    (h : ∀ i j : Fin (n + 2), i ≤ j → d j.succ ≫ d' i = d i.castSucc ≫ d' j) :
    (∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • d i) ≫
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • d' i) = 0 := by
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, ← Finset.sum_product']
  -- The pairs `(i, j)` with `j ≤ i` cancel against the others.
  let S : Finset (Fin (n + 2) × Fin (n + 3)) := {ij | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  have hS {ij : Fin (n + 2) × Fin (n + 3)} : ij ∈ S ↔ (ij.2 : ℕ) ≤ (ij.1 : ℕ) := by simp [S]
  refine Finset.sum_bij
    (fun ij hij => (ij.2.castLT ((hS.1 hij).trans_lt ij.1.is_lt), ij.1.succ)) ?_ ?_ ?_ ?_
  · intro ij hij
    rw [hS] at hij
    simp only [Finset.mem_compl, hS, Fin.val_succ, Fin.val_castLT]
    lia
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castLT, Fin.val_succ] at h ⊢
    lia
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_compl, hS, not_le] at hij
    refine ⟨(j.pred (by rintro rfl; simp at hij), i.castSucc), ?_, by simp⟩
    simp only [hS, Fin.val_castSucc, Fin.val_pred]
    lia
  · rintro ⟨i, j⟩ hij
    have key := h (j.castLT ((hS.1 hij).trans_lt i.is_lt)) i (hS.1 hij)
    rw [Fin.castSucc_castLT] at key
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← neg_smul, key,
      Fin.val_succ, Fin.val_castLT]
    congr 1
    rw [pow_succ, mul_neg_one, mul_neg, neg_neg, mul_comm]

/-- The face `d_i` of a semisimplicial object. It is induced by the order embedding that omits the
value `i`. -/
def face (X : SemiSimplexCategoryᵒᵖ ⥤ C) (n : ℕ) (i : Fin (n + 2)) :
    X.obj (op ⦋n + 1⦌ₛ) ⟶ X.obj (op ⦋n⦌ₛ) :=
  X.map (SemiSimplexCategory.homEquiv.symm i.succAboveOrderEmb).op

omit [Preadditive C] in
/-- The simplicial identity for the faces of a semisimplicial object. -/
theorem face_comp_face (X : SemiSimplexCategoryᵒᵖ ⥤ C) (n : ℕ) {i j : Fin (n + 2)} (h : i ≤ j) :
    face X (n + 1) j.succ ≫ face X n i = face X (n + 1) i.castSucc ≫ face X n j := by
  simp only [face, ← X.map_comp, ← op_comp]
  congr 2
  exact SemiSimplexCategory.toSimplexCategory.map_injective (SimplexCategory.δ_comp_δ h)

/-- The alternating sum of the faces of a semisimplicial object, from degree `n + 1` to degree
`n`. -/
def differential (X : SemiSimplexCategoryᵒᵖ ⥤ C) (n : ℕ) :
    X.obj (op ⦋n + 1⦌ₛ) ⟶ X.obj (op ⦋n⦌ₛ) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • face X n i

/-- The alternating sums of the faces of a semisimplicial object form a differential. -/
theorem differential_comp_differential (X : SemiSimplexCategoryᵒᵖ ⥤ C) (n : ℕ) :
    differential X (n + 1) ≫ differential X n = 0 :=
  alternatingSum_comp_alternatingSum _ _ fun _ _ => face_comp_face X n

/-- The alternating face map complex of a semisimplicial object. -/
def alternatingFaceMapComplex (X : SemiSimplexCategoryᵒᵖ ⥤ C) : ChainComplex C ℕ :=
  ChainComplex.of (fun n => X.obj (op ⦋n⦌ₛ)) (differential X) (differential_comp_differential X)

/-- The differentials of the alternating face map complex. -/
@[simp]
theorem alternatingFaceMapComplex_d (X : SemiSimplexCategoryᵒᵖ ⥤ C) (n : ℕ) :
    (alternatingFaceMapComplex X).d (n + 1) n = differential X n :=
  ChainComplex.of_d (fun n => X.obj (op ⦋n⦌ₛ)) (differential X) n

/-- The complex of the semisimplicial object that underlies a simplicial object is Mathlib's
alternating face map complex. -/
theorem alternatingFaceMapComplex_toSimplexCategory (Y : SimplicialObject C) :
    alternatingFaceMapComplex (SemiSimplexCategory.toSimplexCategory.op ⋙ Y) =
      (AlgebraicTopology.alternatingFaceMapComplex C).obj Y :=
  rfl

end HigherAlgebra.SemiSimplicial
