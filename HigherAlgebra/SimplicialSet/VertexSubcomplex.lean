module

public import LeanFormalizations.Quasicategories.ComponentSubcomplex
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Simplicial subsets given by a condition on vertices

A predicate `T` on the vertices of a simplicial set `Y` determines the simplicial subset
`vertexSubcomplex T` of all simplices whose vertices satisfy `T`. A map into `Y` factors through it
when the images of all vertices satisfy `T`, and two maps into it are homotopic if they are
homotopic as maps into `Y`. If `T` is invariant along edges, then the subset is a union of
components, and it is a Kan complex when `Y` is one.

Two general facts on simplicial homotopies are added: a homotopy of maps to a product can be given
in each factor, and a map homotopic to a composite of homotopy equivalences of Kan complexes is a
homotopy equivalence.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse componentSubcomplex
  simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

variable {A Y : SSet.{u}} {T : Y _⦋0⦌ → Prop}

/-- The simplices of `Y` whose vertices all satisfy `T`. -/
def vertexSubcomplex (T : Y _⦋0⦌ → Prop) : Y.Subcomplex where
  obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop, T (Y.map v.op s)}
  map g s hs v := by simpa using hs (v ≫ g.unop)

/-- A vertex belongs to `vertexSubcomplex T` exactly when it satisfies `T`. -/
theorem mem_vertexSubcomplex_zero {s : Y _⦋0⦌} :
    s ∈ (vertexSubcomplex T).obj (op ⦋0⦌) ↔ T s := by
  constructor
  · intro h
    simpa using h (𝟙 _)
  · intro h v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    simpa using h

/-- The image of a map is contained in `vertexSubcomplex T` when the images of all vertices satisfy
`T`. -/
theorem range_le_vertexSubcomplex (k : A ⟶ Y) (h : ∀ a : A _⦋0⦌, T (k.app _ a)) :
    Subcomplex.range k ≤ vertexSubcomplex T := by
  rintro n _ ⟨a, rfl⟩ v
  have hv : k.app _ (A.map v.op a) = Y.map v.op (k.app n a) :=
    ConcreteCategory.congr_hom (k.naturality v.op) a
  exact hv ▸ h _

/-- Two maps to `vertexSubcomplex T` are homotopic if they are homotopic as maps to `Y`. -/
theorem nonempty_homotopy_of_comp_ι {φ ψ : A ⟶ (vertexSubcomplex T : SSet.{u})}
    (H : Nonempty (SSet.Homotopy (φ ≫ (vertexSubcomplex T).ι) (ψ ≫ (vertexSubcomplex T).ι))) :
    Nonempty (SSet.Homotopy φ ψ) := by
  obtain ⟨H⟩ := H
  obtain ⟨K, h₀, h₁⟩ : ∃ K : A ⊗ Δ[1] ⟶ Y, ι₀ ≫ K = φ ≫ (vertexSubcomplex T).ι ∧
      ι₁ ≫ K = ψ ≫ (vertexSubcomplex T).ι := ⟨H.h, H.h₀, H.h₁⟩
  -- every vertex of the cylinder belongs to one of its two ends
  have key : Subcomplex.range K ≤ vertexSubcomplex T := by
    refine range_le_vertexSubcomplex K ?_
    rintro ⟨a, t⟩
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases t
    · have h : K.app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm 0) = (φ.app _ a).val :=
        ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) a
      exact h ▸ mem_vertexSubcomplex_zero.1 (φ.app _ a).property
    · have h : K.app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm 1) = (ψ.app _ a).val :=
        ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) a
      exact h ▸ mem_vertexSubcomplex_zero.1 (ψ.app _ a).property
  refine ⟨simplicialHomotopyOfCylinder (Subcomplex.lift K key) ?_ ?_⟩ <;>
    rw [← cancel_mono (vertexSubcomplex T).ι, Category.assoc, Subcomplex.lift_ι]
  exacts [h₀, h₁]

/-- If `T` is invariant along edges, then `vertexSubcomplex T` is a union of components. -/
theorem vertexSubcomplex_eq_componentSubcomplex
    (hT : ∀ ⦃s t : Y _⦋0⦌⦄, Edge s t → (T s ↔ T t)) :
    vertexSubcomplex T = componentSubcomplex (π₀.lift T fun _ _ e ↦ propext (hT e)) :=
  rfl

/-- If `T` is invariant along edges and `Y` is a Kan complex, then `vertexSubcomplex T` is a Kan
complex. -/
theorem kanComplex_vertexSubcomplex [Y.KanComplex]
    (hT : ∀ ⦃s t : Y _⦋0⦌⦄, Edge s t → (T s ↔ T t)) :
    (vertexSubcomplex T : SSet.{u}).KanComplex := by
  rw [vertexSubcomplex_eq_componentSubcomplex hT]
  exact LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex _

/-- Maps to a product are homotopic if their components are. -/
theorem nonempty_homotopy_pi {J : Type u} {B : J → SSet.{u}} {f g : A ⟶ ∏ᶜ B}
    (H : ∀ j, Nonempty (SSet.Homotopy (f ≫ Pi.π B j) (g ≫ Pi.π B j))) :
    Nonempty (SSet.Homotopy f g) := by
  have H' (j) : ∃ K : A ⊗ Δ[1] ⟶ B j, ι₀ ≫ K = f ≫ Pi.π B j ∧ ι₁ ≫ K = g ≫ Pi.π B j :=
    ⟨(H j).some.h, (H j).some.h₀, (H j).some.h₁⟩
  choose K h₀ h₁ using H'
  refine ⟨simplicialHomotopyOfCylinder (Pi.lift K) ?_ ?_⟩ <;>
    refine Pi.hom_ext _ _ fun j ↦ ?_ <;>
    rw [Category.assoc, Limits.Pi.lift_comp_π]
  exacts [h₀ j, h₁ j]

/-- A map of Kan complexes that is homotopic to a composite of two homotopy equivalences is a
homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_of_homotopy_comp {B C : SSet.{u}} [A.KanComplex]
    [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g)
    (H : Nonempty (SSet.Homotopy (f ≫ g) h)) : HasSimplicialHomotopyInverse h := by
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan] at hf hg ⊢
  rw [← (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 H, Functor.map_comp]
  infer_instance

end HigherAlgebra.SimplicialSet
