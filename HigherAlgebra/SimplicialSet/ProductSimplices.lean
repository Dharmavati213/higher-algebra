module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Simplices of categorical products

A simplex of a product `∏ᶜ K` of simplicial sets is the same as a family of simplices of the
factors. This file defines the simplex `SSet.piMk x` with the components `x`. It is given by the map
from a standard simplex whose components belong to `x`. The rules say how it behaves under
projections, under the simplicial operators and under maps into the product.

The same is done for a product `(∏ᶜ K) ⊗ L` with one more factor.

`HigherToposTheory.pi_simplex_ext` and `HigherToposTheory.exists_pi_simplex` describe the simplices
of a product only if the index type and the factors lie in one universe. Here they may lie in
different ones.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite

universe v w

namespace SSet

variable {J : Type w} {K : J → SSet.{v}} [HasProduct K] {n : SimplexCategoryᵒᵖ}

/-- The simplex of a product with given components. -/
noncomputable def piMk (x : ∀ j, (K j).obj n) : (∏ᶜ K).obj n :=
  yonedaEquiv (Pi.lift fun j ↦ yonedaEquiv.symm (x j) : stdSimplex.obj n.unop ⟶ _)

/-- The components of `piMk x` are the simplices `x j`. -/
@[simp]
theorem π_app_piMk (x : ∀ j, (K j).obj n) (j : J) : (Pi.π K j).app n (piMk x) = x j := by
  have h := yonedaEquiv_comp (Pi.lift fun j ↦ yonedaEquiv.symm (x j) :
    stdSimplex.obj n.unop ⟶ ∏ᶜ K) (Pi.π K j)
  rw [limit.lift_π] at h
  exact h.symm.trans (Equiv.apply_symm_apply _ _)

/-- Two simplices of a product are equal if their components are equal. -/
theorem piMk_ext {s t : (∏ᶜ K).obj n}
    (h : ∀ j, (Pi.π K j).app n s = (Pi.π K j).app n t) : s = t := by
  apply (yonedaEquiv (X := ∏ᶜ K) (n := n.unop)).symm.injective
  refine Pi.hom_ext _ _ fun j ↦ ?_
  rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
  exact congrArg _ (h j)

/-- A simplex of a product is determined by its components. -/
theorem piMk_π_app (s : (∏ᶜ K).obj n) : piMk (fun j ↦ (Pi.π K j).app n s) = s :=
  piMk_ext fun j ↦ π_app_piMk _ j

/-- A map into a product acts on simplices by its components. -/
theorem piLift_app {X : SSet.{v}} (f : ∀ j, X ⟶ K j) (x : X.obj n) :
    (Pi.lift f).app n x = piMk fun j ↦ (f j).app n x := by
  refine piMk_ext fun j ↦ ?_
  rw [π_app_piMk]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (limit.lift_π (Fan.mk X f) ⟨j⟩) n) x

/-- The simplicial operators act on each component. -/
theorem map_piMk {m : SimplexCategoryᵒᵖ} (s : n ⟶ m) (x : ∀ j, (K j).obj n) :
    (∏ᶜ K).map s (piMk x) = piMk fun j ↦ (K j).map s (x j) := by
  refine piMk_ext fun j ↦ ?_
  rw [π_app_piMk, NatTrans.naturality_apply, π_app_piMk]

variable {L : SSet.{v}}

/-- The simplex of `(∏ᶜ K) ⊗ L` with given components. -/
noncomputable def piTensorMk (x : ∀ j, (K j).obj n) (y : L.obj n) : ((∏ᶜ K) ⊗ L).obj n :=
  (piMk x, y)

/-- A simplex of `(∏ᶜ K) ⊗ L` is determined by its components. -/
theorem piTensorMk_π_app (s : ((∏ᶜ K) ⊗ L).obj n) :
    piTensorMk (fun j ↦ (Pi.π K j).app n s.1) s.2 = s :=
  Prod.ext (piMk_π_app s.1) rfl

/-- The simplicial operators act on each component. -/
theorem map_piTensorMk {m : SimplexCategoryᵒᵖ} (s : n ⟶ m) (x : ∀ j, (K j).obj n) (y : L.obj n) :
    ((∏ᶜ K) ⊗ L).map s (piTensorMk x y) = piTensorMk (fun j ↦ (K j).map s (x j)) (L.map s y) :=
  Prod.ext (map_piMk s x) rfl

/-- A map into `(∏ᶜ K) ⊗ L` acts on simplices by its components. -/
theorem lift_piLift_app {X : SSet.{v}} (f : ∀ j, X ⟶ K j) (g : X ⟶ L) (x : X.obj n) :
    (CartesianMonoidalCategory.lift (Pi.lift f) g).app n x =
      piTensorMk (fun j ↦ (f j).app n x) (g.app n x) :=
  Prod.ext (piLift_app f x) rfl

end SSet
