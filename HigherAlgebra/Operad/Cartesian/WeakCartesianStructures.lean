module

public import HigherAlgebra.FinitePointed.InverseImageMaps
public import HigherAlgebra.Limits.ProductCones
public import HigherAlgebra.Operad.InfinityOperad
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Lax and weak Cartesian structures

Let `p : X ⟶ N(Fin∗)` be an ∞-operad and `D` a quasicategory. A map `π : X ⟶ D` is a lax Cartesian
structure if it sends an object `x` over `N` to the product of the values at the targets of the
coCartesian edges `x ⟶ x i` over the maps `ρ N i`. If `X` is symmetric monoidal, a lax Cartesian
structure is a weak Cartesian structure if it sends coCartesian edges over active maps to `⟨1⟩` to
equivalences.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Opposite SSet
open HigherAlgebra.Quasicategories (yonedaEquiv_symm_edge_map)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge nerveEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X D : SSet.{u}}

/-- A map `π` is a lax Cartesian structure if it sends every object `x` over `⟨n⟩` to the product of
the values at the targets of the coCartesian edges from `x` over the maps `ρ ⟨n⟩ i`. -/
def IsLaxCartesianStructure (p : X ⟶ FinitePointed.nerve.{u}) (π : X ⟶ D) : Prop :=
  ∀ (n : ℕ) (c : X _⦋0⦌), p.app (op ⦋0⦌) c = ComposableArrows.mk₀ (FinitePointed.obj n) →
    ∀ e : ULift.{u} (Fin n) → ((Δ[1] : SSet.{u}) ⟶ X),
      (∀ i, stdSimplex.δ 1 ≫ e i = SSet.const c ∧
        e i ≫ p = nerveEdge (ρ (FinitePointed.obj n) i) ∧ IsCocartesianEdge p (e i)) →
      IsProductCone (π.app (op ⦋0⦌) c) (fun i ↦ e i ≫ π)

/-- A lax Cartesian structure on a symmetric monoidal quasicategory is a weak Cartesian structure if
it sends coCartesian edges over active maps to `⟨1⟩` to equivalences. -/
def IsWeakCartesianStructure [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) (π : X ⟶ D) :
    Prop :=
  IsLaxCartesianStructure p π ∧ (IsCocartesianFibration p ∧ IsInfinityOperad p) ∧
    ∀ (n : ℕ) (α : FinitePointed.obj n ⟶ FinitePointed.obj 1), IsActive α →
      ∀ f : (Δ[1] : SSet.{u}) ⟶ X, f ≫ p = nerveEdge α → IsCocartesianEdge p f →
        IsEquivalenceEdge (f ≫ π)

variable {p : X ⟶ FinitePointed.nerve.{u}} {π : X ⟶ D}

/-- Lax Cartesian structures in terms of the homotopy category. -/
theorem isLaxCartesianStructure_iff [D.Quasicategory] : IsLaxCartesianStructure p π ↔
    ∀ (N : FinitePointed.{u}) (x : X _⦋0⦌), p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
      ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge x (z i)),
        (∀ i, IsCocartesianLift p (e i) (ρ N i)) →
          ExhibitsProduct fun i ↦ homMk ((e i).map π) := by
  constructor
  · intro h N x hx z e he
    refine (isProductCone_iff_exhibitsProduct _).1 ?_
    simp only [yonedaEquiv_symm_edge_map]
    exact h N.arity x hx _ fun i ↦ ⟨(e i).δ_one_yonedaEquiv_symm.trans
      (SSet.yonedaEquiv_symm_zero _), (symm_edge_comp_eq_nerveEdge_iff _ _).2 (he i).1, (he i).2⟩
  · intro h n x hx e he
    let e' (i) : Edge x (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e i)) :=
      Edge.mk (SSet.yonedaEquiv (e i))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, (he i).1, SSet.yonedaEquiv_const])
      (stdSimplex.yonedaEquiv_δ_comp _ _).symm
    have he' (i) : SSet.yonedaEquiv.symm (e' i).edge = e i := Equiv.symm_apply_apply _ _
    have := (isProductCone_iff_exhibitsProduct _).2 (h (FinitePointed.obj n) x hx _ e' fun i ↦
      ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 (by rw [he']; exact (he i).2.1), by
        rw [he']; exact (he i).2.2⟩)
    simpa only [yonedaEquiv_symm_edge_map, he'] using this

end HigherAlgebra.Operad
