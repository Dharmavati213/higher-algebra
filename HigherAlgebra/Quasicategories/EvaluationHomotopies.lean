module

public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherToposTheory.Chapter5.LocalObjectLimits

/-!
# Homotopies between evaluations

Let `W : K ⟶ Fun(Z, C)` be a map of simplicial sets. An edge `z ⟶ z'` of `Z` gives a homotopy from
the evaluation of `W` at `z` to the evaluation at `z'`. Its edge at `x` is the image of the given
edge under the diagram `W x` (`exists_homotopy_evalAtVertex`). A homotopy `η` from a functor
`Z × C ⟶ C` to the projection gives a homotopy from the evaluation at `z` of the composite of
`G : K ⟶ C` with this functor to `G` (`exists_homotopy_evalAtVertex_of_uncurry`).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.SliceClassification
open SSet (mapHomotopyCategory Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {C K Z : SSet.{u}}

private theorem const_app_zero {A B : SSet.{u}} (b : B _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const b : A ⟶ B).app (op ⦋0⦌) a = b :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ B.map f.op b) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
    (by rw [op_id, B.map_id]; rfl)

/-- A transformation from `T` to the constant functors gives a transformation from the evaluation of
`T` at each vertex to the identity. -/
theorem exists_homotopy_evalAtVertex_of_uncurry {T : C ⟶ (ihom Z).obj C}
    (η : SSet.Homotopy (uncurry T) (snd Z C)) (z : Z _⦋0⦌) (G : K ⟶ C) :
    ∃ H : SSet.Homotopy ((G ≫ T) ≫ evalAtVertex z C) G, ∀ x : K _⦋0⦌,
      SSet.yonedaEquiv.symm (homEdge H x).edge =
        lift (SSet.const (z, G.app (op ⦋0⦌) x)) (𝟙 Δ[1]) ≫ η.h := by
  have key : ∀ F₀ F₁ : K ⟶ C, lift (SSet.const z) G ≫ uncurry T = F₀ →
      lift (SSet.const z) G ≫ snd Z C = F₁ → ∃ H : SSet.Homotopy F₀ F₁, ∀ x : K _⦋0⦌,
      SSet.yonedaEquiv.symm (homEdge H x).edge =
        lift (SSet.const (z, G.app (op ⦋0⦌) x)) (𝟙 Δ[1]) ≫ η.h := by
    rintro _ _ rfl rfl
    refine ⟨homotopyPrecomp (lift (SSet.const z) G) η, fun x ↦ ?_⟩
    rw [homEdge_homotopyPrecomp, homEdge_yoneda]
    have hz : (lift (SSet.const z) G : K ⟶ Z ⊗ C).app (op ⦋0⦌) x = (z, G.app (op ⦋0⦌) x) :=
      Prod.ext (const_app_zero z x) rfl
    rw [hz]
  refine key _ _ ?_ (CartesianMonoidalCategory.lift_snd _ _)
  rw [comp_evalAtVertex, uncurry_natural_left, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]

/-- An edge of `Z` gives a transformation between the evaluations at its ends. -/
theorem exists_homotopy_evalAtVertex (W : K ⟶ (ihom Z).obj C) (f : (Δ[1] : SSet.{u}) ⟶ Z)
    {z z' : Z _⦋0⦌}
    (h₀ : f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = z)
    (h₁ : f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = z') :
    ∃ H : SSet.Homotopy (W ≫ evalAtVertex z C) (W ≫ evalAtVertex z' C), ∀ x : K _⦋0⦌,
      SSet.yonedaEquiv.symm (homEdge H x).edge =
        f ≫ (SSet.functionSpaceVertexEquiv Z C).symm (W.app (op ⦋0⦌) x) := by
  have key (i : Fin 2) : lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
      lift (snd K Δ[1] ≫ f) (fst K Δ[1]) ≫ uncurry W =
        W ≫ evalAtVertex (f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) C := by
    rw [comp_evalAtVertex, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  subst h₀ h₁
  refine ⟨HigherAlgebra.Quasicategory.homotopyOfCylinder
    (lift (snd K Δ[1] ≫ f) (fst K Δ[1]) ≫ uncurry W) (key 0) (key 1), fun x ↦ ?_⟩
  rw [homEdge_yoneda, LocalEquivalences.functionSpaceVertexEquiv_symm_app]
  change _ ≫ lift _ _ ≫ uncurry W = _
  rw [← Category.assoc, ← Category.assoc]
  congr 1

end HigherAlgebra.Quasicategories
