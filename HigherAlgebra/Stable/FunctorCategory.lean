module

public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Stability of functor categories

Let `C` be a stable quasicategory and `K` a simplicial set. Then the quasicategory `Fun(K, C)` is
stable. All finite limits and colimits of diagrams of functors exist and are computed at each vertex
of `K`, so a square of functors is a pullback square or a pushout square if it is one at each
vertex. The constant functor on a zero object is a zero object.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsZero IsInitial)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] (K : SSet.{u})

omit [C.Quasicategory] in
private theorem evalAtVertex_const (z : C _⦋0⦌) (k : K _⦋0⦌) : (evalAtVertex k C).app (op ⦋0⦌)
    (SSet.functionSpaceVertexEquiv K C (SSet.const z)) = z := by
  rw [evalAtVertex_app_functionSpaceVertexEquiv]
  have h := congrArg SSet.yonedaEquiv (SSet.const_comp (X := Δ[0]) k (SSet.const z : K ⟶ C))
  rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  exact h.symm

/-- The constant functor on a zero object is a zero object of the functor quasicategory. -/
theorem isZero_functionSpaceVertexEquiv_const {z : C _⦋0⦌} (hz : IsZero C z) :
    IsZero ((ihom K).obj C) (SSet.functionSpaceVertexEquiv K C (SSet.const z)) := by
  have h (k : K _⦋0⦌) : IsColimitDiagram
      (((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
        SSet.const (SSet.functionSpaceVertexEquiv K C (SSet.const z))) ≫ evalAtVertex k C) := by
    rw [Category.assoc, SSet.const_comp, evalAtVertex_const]
    exact (isInitial_iff_isColimitDiagram_empty z).1 hz.1
  refine ⟨(isInitial_iff_isColimitDiagram_empty _).2
    ((isColimitDiagram_functorSimplicialSet_iff _ fun k => ⟨_, (Category.assoc _ _ _).symm, h k⟩).2
      h), SliceClassification.isFinal_functor_of_pointwise fun k => ?_⟩
  rw [evalAtVertex_const]
  exact hz.2

private theorem isPullbackSquare_iff_evalAtVertex (hC : AdmitsPullbacks C)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C) :
    IsPullbackSquare σ ↔ ∀ k : K _⦋0⦌, IsPullbackSquare (σ ≫ evalAtVertex k C) :=
  isLimitDiagram_functor_iff (horn22LeftConeIsoSquare.hom ≫ σ) fun _ => hC _

private theorem isPushoutSquare_iff_evalAtVertex (hC : AdmitsPushouts C)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C) :
    IsPushoutSquare σ ↔ ∀ k : K _⦋0⦌, IsPushoutSquare (σ ≫ evalAtVertex k C) :=
  isColimitDiagram_functorSimplicialSet_iff (horn20RightConeIsoSquare.hom ≫ σ) fun _ => hC _

/-- The functors from a simplicial set to a stable quasicategory form a stable quasicategory. -/
theorem IsStable.functorCategory (hC : IsStable C) : IsStable ((ihom K).obj C) := by
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  obtain ⟨h₀, h₁, h₂, h₃⟩ := isStable_iff_admitsPullbacks_and_admitsPushouts.1 hC
  refine isStable_iff_admitsPullbacks_and_admitsPushouts.2 ⟨?_, fun p => ?_, fun p => ?_,
    fun σ => ?_⟩
  · obtain ⟨z, hz⟩ := h₀
    exact ⟨_, isZero_functionSpaceVertexEquiv_const K hz⟩
  · obtain ⟨c, h, hc, -⟩ := exists_pointwiseLimitDiagram p fun k => h₁ _
    exact ⟨c, h, hc⟩
  · exact exists_colimitDiagram_functorSimplicialSet p fun k => h₂ _
  · rw [isPushoutSquare_iff_evalAtVertex K h₂, isPullbackSquare_iff_evalAtVertex K h₁]
    exact forall_congr' fun k => h₃ _

end HigherAlgebra.Stable
