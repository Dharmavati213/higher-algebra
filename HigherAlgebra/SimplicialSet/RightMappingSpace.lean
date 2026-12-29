module

public import LeanFormalizations.Quasicategories.RightMappingSpaces
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# The simplices of a right mapping space

Let `x` and `y` be vertices of a simplicial set `D`. An `n`-simplex of `rightMappingSpace x y` is a
map from the join of `Δ[n]` and a point to `D`. This join is `Δ[n + 1]`, so the simplex gives an
`(n + 1)`-simplex of `D`. This file shows that `n`-simplices of `rightMappingSpace x y` are the same
as `(n + 1)`-simplices of `D` whose face opposite to the last vertex is constant at `x` and whose
last vertex is `y`. A monotone map `α` acts by its extension that preserves the last vertex.

There is another model of the right mapping space, as a fiber of an overcategory. The module
`HigherToposTheory.Chapter2.RightMappingSpaces` describes maps from `Δ[n]` to this model in a
similar way, see `HigherToposTheory.rightMappingSpaceStdSimplexEquiv`.
-/

@[expose] public section

open CategoryTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.RightMappingSpace

section Extend

/-- The extension of a monotone map that sends the new last element to the new last element. -/
def extendLast {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) →o Fin (n + 2) where
  toFun := Fin.lastCases (Fin.last (n + 1)) fun i => (α i).castSucc
  monotone' i j h := by
    induction j using Fin.lastCases with
    | last => simpa using Fin.le_last _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd h (Fin.castSucc_lt_last j).not_ge
      | cast i => simpa using α.monotone (by simpa using h)

variable {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))

/-- The extension of `α` on the old elements. -/
@[simp]
theorem extendLast_castSucc (i : Fin (m + 1)) : extendLast α i.castSucc = (α i).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (n + 2)) i

/-- The extension of `α` on the last element. -/
@[simp]
theorem extendLast_last : extendLast α (Fin.last (m + 1)) = Fin.last (n + 1) :=
  Fin.lastCases_last (motive := fun _ => Fin (n + 2))

end Extend

variable {D : SSet.{u}} {x y : D _⦋0⦌}

/-- The `(n + 1)`-simplex of `D` that belongs to an `n`-simplex of a right mapping space. -/
noncomputable def toSimplex {n : ℕ} (s : (rightMappingSpace x y) _⦋n⦌) : D _⦋n + 1⦌ :=
  SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫
    (rightMappingSpaceHomEquiv Δ[n] x y (SSet.yonedaEquiv.symm s)).val)

private theorem inl_eq (n : ℕ) :
    AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌ = SimplexCategory.δ (Fin.last (n + 1)) := by
  ext i : 3
  rw [AugmentedSimplexCategory.inl'_eval]
  exact (Fin.succAbove_last_apply i).symm

private theorem inr_eq (n : ℕ) : AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌ =
    SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)) := by
  ext i : 3
  rw [AugmentedSimplexCategory.inr'_eval]
  fin_cases i
  rfl

/-- A simplex of a right mapping space is determined by the simplex of `D`. -/
theorem toSimplex_injective (n : ℕ) :
    Function.Injective (toSimplex (x := x) (y := y) (n := n)) := fun _ _ h =>
  SSet.yonedaEquiv.symm.injective ((rightMappingSpaceHomEquiv _ x y).injective
    (Subtype.ext ((cancel_epi _).1 (SSet.yonedaEquiv.injective h))))

/-- The simplices of `D` that come from the right mapping space are those whose face opposite to
the last vertex is constant at `x` and whose last vertex is `y`. -/
theorem exists_toSimplex_eq_iff (n : ℕ) (t : D _⦋n + 1⦌) :
    (∃ s : (rightMappingSpace x y) _⦋n⦌, toSimplex s = t) ↔
      D.δ (Fin.last (n + 1)) t = D.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x ∧
        D.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op t = y := by
  have hl : simplicialJoinInl Δ[n] Δ[0] ≫ (simplicialJoinStdIso n 0).hom ≫
      SSet.yonedaEquiv.symm t = SSet.yonedaEquiv.symm (D.δ (Fin.last (n + 1)) t) := by
    rw [← Category.assoc, simplicialJoinStdIso_inl, inl_eq]
    apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality]
    simp only [Equiv.apply_symm_apply]
    rfl
  have hr : simplicialJoinInr Δ[n] Δ[0] ≫ (simplicialJoinStdIso n 0).hom ≫
      SSet.yonedaEquiv.symm t = SSet.yonedaEquiv.symm
        (D.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op t) := by
    rw [← Category.assoc, simplicialJoinStdIso_inr, inr_eq]
    apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality]
    simp only [Equiv.apply_symm_apply]
  have key : (simplicialJoinInl Δ[n] Δ[0] ≫ (simplicialJoinStdIso n 0).hom ≫
        SSet.yonedaEquiv.symm t = SSet.const x ∧
      simplicialJoinInr Δ[n] Δ[0] ≫ (simplicialJoinStdIso n 0).hom ≫
        SSet.yonedaEquiv.symm t = SSet.const y) ↔
      D.δ (Fin.last (n + 1)) t = D.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x ∧
        D.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op t = y := by
    rw [hl, hr, Equiv.symm_apply_eq, Equiv.symm_apply_eq, SSet.yonedaEquiv_const]
    refine and_congr (Eq.congr rfl rfl) (Eq.congr rfl ?_)
    simp
  rw [← key]
  constructor
  · rintro ⟨s, rfl⟩
    simp only [toSimplex, Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]
    exact (rightMappingSpaceHomEquiv _ x y _).property
  · intro h
    refine ⟨SSet.yonedaEquiv ((rightMappingSpaceHomEquiv _ x y).symm ⟨_, h⟩), ?_⟩
    simp [toSimplex]

/-- A map `α` acts on the simplices of `D` by the map `β` that extends `α` and preserves the last
vertex. -/
theorem toSimplex_map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (β : ⦋m + 1⦌ ⟶ ⦋n + 1⦌)
    (h1 : ∀ i : Fin (m + 1), β.toOrderHom i.castSucc = (α.toOrderHom i).castSucc)
    (h2 : β.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1))
    (s : (rightMappingSpace x y) _⦋n⦌) :
    toSimplex ((rightMappingSpace x y).map α.op s) = D.map β.op (toSimplex s) := by
  have hβ : β = AugmentedSimplexCategory.tensorHomOf α (𝟙 ⦋0⦌) := by
    apply AugmentedSimplexCategory.tensorObj_hom_ext (x := .of ⦋m⦌) (y := .of ⦋0⦌)
      (z := .of ⦋n + 1⦌)
    · refine Eq.trans ?_ (AugmentedSimplexCategory.inl_comp_tensorHom (x₁ := .of ⦋m⦌)
        (y₁ := .of ⦋n⦌) (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) α (𝟙 ⦋0⦌)).symm
      change AugmentedSimplexCategory.inl' ⦋m⦌ ⦋0⦌ ≫ β = α ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌
      rw [inl_eq, inl_eq]
      ext i : 3
      change β.toOrderHom ((Fin.last (m + 1)).succAbove i) =
        (Fin.last (n + 1)).succAbove (α.toOrderHom i)
      rw [Fin.succAbove_last_apply, Fin.succAbove_last_apply, h1]
    · refine Eq.trans ?_ (AugmentedSimplexCategory.inr_comp_tensorHom (x₁ := .of ⦋m⦌)
        (y₁ := .of ⦋n⦌) (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) α (𝟙 ⦋0⦌)).symm
      change AugmentedSimplexCategory.inr' ⦋m⦌ ⦋0⦌ ≫ β =
        𝟙 _ ≫ AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌
      rw [inr_eq, inr_eq]
      ext i : 3
      exact h2
  have e0 : SSet.yonedaEquiv.symm ((rightMappingSpace x y).map α.op s) =
      SSet.stdSimplex.map α ≫ SSet.yonedaEquiv.symm s := by
    apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality]
    simp
  have h := simplicialJoinStdIso_naturality.{u} α (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id, ← hβ] at h
  rw [toSimplex, toSimplex, SSet.yonedaEquiv_naturality, e0, rightMappingSpaceHomEquiv_naturality]
  congr 1
  have h' : (simplicialJoinStdIso m 0).inv ≫ simplicialJoinBifunctor.map
      (Prod.mkHom (SSet.stdSimplex.map α) (𝟙 (Δ[0] : SSet.{u}))) =
      SSet.stdSimplex.map β ≫ (simplicialJoinStdIso n 0).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ _) h').trans (Category.assoc _ _ _))

/-- A map `α` acts on the simplices of `D` by its extension `extendLast α`. -/
theorem toSimplex_map_extendLast {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (s : (rightMappingSpace x y) _⦋n⦌) :
    toSimplex ((rightMappingSpace x y).map α.op s) =
      D.map (SimplexCategory.mkHom (extendLast α.toOrderHom)).op (toSimplex s) :=
  toSimplex_map α (SimplexCategory.mkHom (extendLast α.toOrderHom))
    (extendLast_castSucc α.toOrderHom) (extendLast_last α.toOrderHom) s

end HigherAlgebra.RightMappingSpace
