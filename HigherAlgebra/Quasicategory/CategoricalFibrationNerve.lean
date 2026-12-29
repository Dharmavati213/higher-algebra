module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Categorical fibrations over the nerve of a category

A map `p : X ⟶ N(C)` from a quasicategory to the nerve of an ordinary category is an inner
fibration. It is a categorical fibration as soon as every isomorphism of `C` has a coCartesian lift
with given source, because a coCartesian lift of an isomorphism is invertible.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- A map from a quasicategory to the nerve of a category is a categorical fibration if every
isomorphism of the category has a coCartesian lift with given source. -/
theorem categoricalFibrations_of_exists_isCocartesianLift {C : Type u} [SmallCategory C]
    {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ nerve C}
    (h : ∀ ⦃M N : C⦄ (f : M ⟶ N), IsIso f → ∀ x : X _⦋0⦌,
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
      ∃ (y : X _⦋0⦌) (e : Edge x y), IsCocartesianLift p e f) :
    categoricalFibrations p := by
  have ip : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  refine (categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges p).2 ⟨ip, ?_⟩
  rintro a e ha ⟨I⟩
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective a
  obtain ⟨M, N, f, hf⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv e)
  have hsrc : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M := by
    have h := congrArg SSet.yonedaEquiv ha
    rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp, hf] at h
    exact h.trans (ComposableArrows.ext₀ rfl)
  have hE : EdgeOver (𝟙 (nerve C)) (Edge.mk' (SSet.yonedaEquiv e)) f := hf
  obtain ⟨g, hg⟩ := exists_edgeOver (p := 𝟙 (nerve C)) I.inv hE.target hE.source
  have hiso : IsIso f := ⟨g, (hE.comp I.homInvId hg).unique (EdgeOver.id hE.source),
    (hg.comp I.invHomId hE).unique (EdgeOver.id hE.target)⟩
  obtain ⟨y, k, hk, hc⟩ := h f hiso x hsrc
  obtain ⟨J⟩ := nonempty_invStruct_of_isCocartesianEdge (p := p) k hc ⟨I.ofEq (hf.trans hk.symm)⟩
  refine ⟨SSet.yonedaEquiv.symm k.edge, ?_, ?_, ⟨J.ofEq (Equiv.apply_symm_apply _ _).symm⟩⟩
  · rw [k.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [SSet.yonedaEquiv_symm_comp]
    exact SSet.yonedaEquiv.symm_apply_eq.2 (Eq.trans hk hf.symm)

end HigherAlgebra.Quasicategory
