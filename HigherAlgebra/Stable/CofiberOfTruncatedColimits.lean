module

public import HigherAlgebra.Stable.SuspensionObjects
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherAlgebra.Pointed.TruncatedColimit
import HigherAlgebra.Pointed.FiberUniqueness
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.ColimitsOfCofiberSequences
import HigherAlgebra.Stable.PointwiseSquares
import HigherToposTheory.Chapter6.EquivalencePullbackSquares

/-!
# Cofibers of maps between colimits of truncated simplicial objects

Let `X ⟶ Y` be a map between two functors from the opposite of the category of the ordinals `[k]`
with `k ≤ n` to a stable quasicategory, and suppose that `X [k] ⟶ Y [k]` is an equivalence for
`k < n`. We prove that the cofiber of the map between the colimits is the `n`-fold suspension of the
cofiber of `X [n] ⟶ Y [n]` (`nonempty_iso_cofiber_truncatedColimit`).

The cofibers of the maps `X [k] ⟶ Y [k]` form a functor of `[k]`, and its colimit is the cofiber of
the map between the colimits. This functor is zero at `[k]` for `k < n`. So its colimit is the
`n`-fold suspension of its value at `[n]`.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.SimplicialSet
open HigherAlgebra.SimplexCategory
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- The cofiber of an equivalence is a zero object. -/
theorem isZero_cofiber_of_isEquivalenceEdge
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ)
    (h : IsEquivalenceEdge (squareTopEdge σ)) :
    IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
  have h₁ : IsIso (homMk (Edge.mk' (yonedaEquiv (SSet.ι₁ ≫ σ)))) :=
    (isPushoutSquare_iff_isEquivalenceEdge_ι₁ σ h).1 hσ.2
  have e₀ : C.δ 1 (yonedaEquiv (SSet.ι₁ ≫ σ)) = σ.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      yonedaEquiv_const]
    rfl
  have e₁ : C.δ 0 (yonedaEquiv (SSet.ι₁ ≫ σ)) = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      yonedaEquiv_const]
    rfl
  rw [← e₁]
  exact isZero_of_nonempty_iso (e₀ ▸ hσ.1)
    ⟨asIso (homMk (Edge.mk' (yonedaEquiv (SSet.ι₁ ≫ σ))))⟩

private theorem nonempty_iso_gridVertex (hC : IsStable C) {n : ℕ}
    {H : (Δ[n] : SSet.{u}) ⊗ Δ[n] ⟶ C} (hH : IsSuspensionGrid H) {s : ℤ → C _⦋0⦌}
    (hs : IsSuspensionFamily s) (h : Nonempty (mk (H.app _ (gridVertex 0 0)) ≅ mk (s 0)))
    (k : Fin (n + 1)) : Nonempty (mk (H.app _ (gridVertex k k)) ≅ mk (s (k : ℕ))) := by
  induction k using Fin.induction with
  | zero => exact h
  | succ k ih =>
    obtain ⟨i⟩ := ih
    have hv (a b : Fin 2) : (gridSquare k).app (op ⦋0⦌) (squareShapeVertex.{u} a b) =
        gridVertex ((SimplexCategory.mkOfSucc k).toOrderHom a)
          ((SimplexCategory.mkOfSucc k).toOrderHom b) := rfl
    have hz (a b : Fin (n + 1)) (h : a ≠ b) := hH.isZero a b h
    have hk : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ).ne
    refine IsSuspension.nonempty_iso_right hC (x := H.app _ (gridVertex k.castSucc k.castSucc))
      ⟨gridSquare k ≫ H, ⟨hz _ _ hk, hH.isPushoutSquare k⟩, hz _ _ hk.symm, rfl, rfl⟩ ?_ i
    simpa using hs (k : ℕ)

/-- Let `h` be a transformation between two colimit cones over the opposite of the category of the
ordinals `[k]` with `k ≤ n`, and suppose that its components at `[k]` with `k < n` are equivalences.
Then the cofiber of the component at the cone point is the `n`-fold suspension of the cofiber of the
component at `[n]`. -/
theorem nonempty_iso_cofiber_truncatedColimit (hC : IsStable C) {n : ℕ}
    {h : simplicialJoin (nerve (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ) Δ[0] ⊗ Δ[1] ⟶ C}
    (h₀ : IsColimitDiagram (SSet.ι₀ ≫ h)) (h₁ : IsColimitDiagram (SSet.ι₁ ≫ h))
    (hh : ∀ a : SimplexCategory.Truncated n, a.obj.len < n → IsEquivalenceEdge
      (sliceRight h ((simplicialJoinInl _ _).app _ (nerveVertex (op ⟨a⟩)))))
    {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ) (hτ : IsCofiberSequence τ)
    (hσ' : squareTopEdge σ = sliceRight h ((simplicialJoinInl _ _).app _
      (nerveVertex (op ⟨⟨⦋n⦌, le_rfl⟩⟩))))
    (hτ' : squareTopEdge τ = sliceRight h (yonedaEquiv (simplicialJoinInr
      (nerve (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ) Δ[0])))
    {s : ℤ → C _⦋0⦌} (hs : IsSuspensionFamily s)
    (hs₀ : Nonempty (mk (σ.app _ (squareShapeVertex 1 1)) ≅ mk (s 0))) :
    Nonempty (mk (τ.app _ (squareShapeVertex 1 1)) ≅ mk (s n)) := by
  obtain ⟨R, hR, hR'⟩ := hC.exists_family_isCofiberSequence h
  have ht (v) : squareTopEdge (sliceRight R v) = sliceRight h v := congrArg (sliceRight · v) hR
  -- The cofibers form a colimit cone.
  have hc : IsColimitDiagram (sliceLeft R (squareShapeVertex 1 1)) := by
    rw [← isColimitConeAt_simplicialJoinInr_iff]
    have e (i : Fin 2) : sliceLeft R (squareShapeVertex i 0) =
        sliceLeft h (stdSimplex.obj₀Equiv.symm i) :=
      congrArg (sliceLeft · (stdSimplex.obj₀Equiv.symm i)) hR
    refine (isColimitConeAt_middle_iff hC (isRightConePoint_simplicialJoinInr _) R hR' ?_).1 ?_
    · rw [e]
      exact (isColimitConeAt_simplicialJoinInr_iff _).2 h₀
    · rw [e]
      exact (isColimitConeAt_simplicialJoinInr_iff _).2 h₁
  have hv (v) : (sliceLeft R (squareShapeVertex 1 1)).app _ v =
      (sliceRight R v).app _ (squareShapeVertex 1 1) := by
    rw [sliceLeft_app_zero, ← sliceRight_app_zero]
  have hz (a : SimplexCategory.Truncated n) (ha : a.obj.len < n) : IsZero C
      ((sliceLeft R (squareShapeVertex 1 1)).app _
        ((simplicialJoinInl _ _).app _ (nerveVertex (op ⟨a⟩)))) := by
    rw [hv]
    exact isZero_cofiber_of_isEquivalenceEdge (hR' _) (by rw [ht]; exact hh a ha)
  -- Compare with a suspension grid.
  obtain ⟨t, htt⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  obtain ⟨H, hH, -, hH₀, -⟩ := htt.exists_isSuspensionGrid
    ((sliceLeft R (squareShapeVertex 1 1)).app _ ((simplicialJoinInl _ _).app _
      (nerveVertex (op ⟨⟨⦋n⦌, le_rfl⟩⟩)))) n
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isFaceMap.{u} n
  obtain ⟨-, θ, -, hθ⟩ := exists_homotopy_truncatedColimit hH hψ hc hz hH₀.symm (𝟙 _)
  have := hθ inferInstance
  obtain ⟨i⟩ := (hR' _).nonempty_iso hσ ((ht _).trans hσ'.symm)
  obtain ⟨j⟩ := hτ.nonempty_iso (hR' _) (hτ'.trans (ht _).symm)
  obtain ⟨k⟩ := hs₀
  have h₂ := nonempty_iso_gridVertex hC hH hs
    ⟨eqToIso (congrArg mk (hH₀.trans (hv _))) ≪≫ i ≪≫ k⟩ (Fin.last n)
  obtain ⟨l⟩ := h₂
  exact ⟨j ≪≫ eqToIso (congrArg mk (hv _).symm) ≪≫ asIso θ ≪≫ l⟩

end HigherAlgebra.Stable
