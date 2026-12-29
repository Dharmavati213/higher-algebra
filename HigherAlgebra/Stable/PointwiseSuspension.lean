module

public import HigherAlgebra.Pointed.SuspensionGroup
public import HigherAlgebra.Quasicategories.MappingSpaceFamilies
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FunctorCategory
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Suspension squares of diagrams

Let `C` be a stable quasicategory and `K` a simplicial set. A square of `K`-diagrams in `C` is a
suspension square if its value at each vertex of `K` is a suspension square. In particular the
functor of constant diagrams preserves suspension squares.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D K : SSet.{u}} [C.Quasicategory]

/-- A diagram whose values are zero objects is a zero object. -/
theorem isZero_of_forall_evalAtVertex (hC : IsStable C) {F : ((ihom K).obj C) _⦋0⦌}
    (h : ∀ k : K _⦋0⦌, IsZero C ((evalAtVertex k C).app _ F)) : IsZero ((ihom K).obj C) F := by
  have := quasicategory_ihom K C
  obtain ⟨z, hz⟩ := hC.1
  exact isZero_of_isFinal (isZero_functionSpaceVertexEquiv_const K hz)
    (SliceClassification.isFinal_functor_of_pointwise fun k => (h k).2)

/-- The constant diagram at a zero object is a zero object. -/
theorem isZero_constVertex {z : C _⦋0⦌} (hz : IsZero C z) :
    IsZero ((ihom K).obj C) (constVertex K z) :=
  isZero_functionSpaceVertexEquiv_const K hz

/-- A functor preserves all zero objects if it preserves one of them. -/
theorem isZero_app_of_isZero [D.Quasicategory] (F : C ⟶ D) {z₀ : C _⦋0⦌} (h₀ : IsZero C z₀)
    (h : IsZero D (F.app _ z₀)) {z : C _⦋0⦌} (hz : IsZero C z) : IsZero D (F.app _ z) := by
  obtain ⟨e⟩ := nonempty_iso_of_isZero h₀ hz
  exact isZero_of_nonempty_iso h ⟨(SSet.mapHomotopyCategory F).mapIso e⟩

/-- A square of diagrams is a suspension square if its value at each vertex is a suspension
square. -/
theorem isSuspensionSquare_of_forall_evalAtVertex (hC : IsStable C) {X S : ((ihom K).obj C) _⦋0⦌}
    {q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj ((ihom K).obj C)) _⦋0⦌}
    (hX : (evalAtVertex (squareShapeVertex 0 0) _).app _ q = X)
    (hS : (evalAtVertex (squareShapeVertex 1 1) _).app _ q = S)
    (h : ∀ k : K _⦋0⦌, IsSuspensionSquare ((evalAtVertex k C).app _ X) ((evalAtVertex k C).app _ S)
      (((ihom _).map (evalAtVertex k C)).app _ q)) : IsSuspensionSquare X S q := by
  have w (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) (k : K _⦋0⦌) :
      (evalAtVertex v C).app _ (((ihom _).map (evalAtVertex k C)).app _ q) =
        (evalAtVertex k C).app _ ((evalAtVertex v _).app _ q) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (ihom_map_comp_evalAtVertex v (evalAtVertex k C)) (op ⦋0⦌)) q
  refine ⟨⟨hX, hS, isZero_of_forall_evalAtVertex hC fun k => w _ k ▸ (h k).one_zero,
    isZero_of_forall_evalAtVertex hC fun k => w _ k ▸ (h k).zero_one⟩, ?_⟩
  obtain ⟨-, -, h₂, -⟩ := isStable_iff_admitsPullbacks_and_admitsPushouts.1 hC
  obtain ⟨σ, rfl⟩ := (SSet.functionSpaceVertexEquiv _ _).surjective q
  rw [Equiv.symm_apply_apply]
  refine (isColimitDiagram_functorSimplicialSet_iff (horn20RightConeIsoSquare.hom ≫ σ)
    fun _ => h₂ _).2 fun k => ?_
  have := (h k).isPushoutSquare
  rw [SSet.functionSpaceVertexEquiv_post, Equiv.symm_apply_apply] at this
  exact this

/-- The square of constant diagrams given by a square. -/
@[expose] noncomputable def constSquare (K : SSet.{u})
    (s : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) :
    ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj ((ihom K).obj C)) _⦋0⦌ :=
  ((ihom _).map (constDiagram K C)).app _ s

/-- The functor of constant diagrams preserves suspension squares. -/
theorem isSuspensionSquare_constSquare (hC : IsStable C) {X S : C _⦋0⦌} {s}
    (h : IsSuspensionSquare X S s) :
    IsSuspensionSquare (constVertex K X) (constVertex K S) (constSquare K s) := by
  have w (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) : (evalAtVertex v _).app _ (constSquare K s) =
      constVertex K ((evalAtVertex v C).app _ s) :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (ihom_map_comp_evalAtVertex v (constDiagram K C)) (op ⦋0⦌)) s).trans
        (constDiagram_app K _)
  refine isSuspensionSquare_of_forall_evalAtVertex hC (by rw [w, h.zero_zero])
    (by rw [w, h.one_one]) fun k => ?_
  rw [evalAtVertex_app_constVertex, evalAtVertex_app_constVertex, constSquare,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp,
    constDiagram_comp_evalAtVertex, (ihom _).map_id]
  exact h

end HigherAlgebra.Stable
