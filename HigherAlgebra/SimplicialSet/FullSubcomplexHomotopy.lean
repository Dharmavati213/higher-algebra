module

public import HigherToposTheory.Chapter1.FullSubcategory
public import LeanFormalizations.Quasicategories.ComponentSubcomplex
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Homotopies into full subcomplexes

Let `Y` be a simplicial set and `P` a predicate on the objects of its homotopy category, that is, on
the vertices of `Y`. The full subcomplex `HigherToposTheory.fullSubcategory Y P` consists of the
simplices whose vertices satisfy `P`. Two maps into it are homotopic if they are homotopic as maps
into `Y`. If `P` is invariant along edges, then the full subcomplex is a union of components, and it
is a Kan complex when `Y` is one.

Two general facts on simplicial homotopies are added: a homotopy of maps to a product can be given
in each factor, and a map homotopic to a composite of homotopy equivalences of Kan complexes is a
homotopy equivalence.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (fullSubcategory mem_fullSubcategory_obj_zero
  range_le_fullSubcategory_of_vertices)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse componentSubcomplex
  simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

variable {A Y : SSet.{u}} {P : ObjectProperty Y.HomotopyCategory}

/-- Two maps to a full subcomplex of `Y` are homotopic if they are homotopic as maps to `Y`. -/
theorem nonempty_homotopy_of_comp_ι {φ ψ : A ⟶ (fullSubcategory Y P : SSet.{u})}
    (H : Nonempty (SSet.Homotopy (φ ≫ (fullSubcategory Y P).ι) (ψ ≫ (fullSubcategory Y P).ι))) :
    Nonempty (SSet.Homotopy φ ψ) := by
  obtain ⟨H⟩ := H
  obtain ⟨K, h₀, h₁⟩ : ∃ K : A ⊗ Δ[1] ⟶ Y, ι₀ ≫ K = φ ≫ (fullSubcategory Y P).ι ∧
      ι₁ ≫ K = ψ ≫ (fullSubcategory Y P).ι := ⟨H.h, H.h₀, H.h₁⟩
  -- every vertex of the cylinder belongs to one of its two ends
  have key : Subcomplex.range K ≤ fullSubcategory Y P := by
    refine range_le_fullSubcategory_of_vertices P K ?_
    rintro ⟨a, t⟩
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases t
    · have h : K.app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm 0) = (φ.app _ a).val :=
        ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) a
      exact h ▸ (mem_fullSubcategory_obj_zero P _).1 (φ.app _ a).property
    · have h : K.app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm 1) = (ψ.app _ a).val :=
        ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) a
      exact h ▸ (mem_fullSubcategory_obj_zero P _).1 (ψ.app _ a).property
  refine ⟨simplicialHomotopyOfCylinder (Subcomplex.lift K key) ?_ ?_⟩ <;>
    rw [← cancel_mono (fullSubcategory Y P).ι, Category.assoc, Subcomplex.lift_ι]
  exacts [h₀, h₁]

/-- If `P` is invariant along edges, then the full subcomplex on `P` is a union of components. -/
theorem fullSubcategory_eq_componentSubcomplex
    (hP : ∀ ⦃s t : Y _⦋0⦌⦄, Edge s t → (P (.mk s) ↔ P (.mk t))) :
    fullSubcategory Y P =
      componentSubcomplex (π₀.lift (fun s ↦ P (.mk s)) fun _ _ e ↦ propext (hP e)) :=
  rfl

/-- If `P` is invariant along edges and `Y` is a Kan complex, then the full subcomplex on `P` is a
Kan complex. -/
theorem kanComplex_fullSubcategory [Y.KanComplex]
    (hP : ∀ ⦃s t : Y _⦋0⦌⦄, Edge s t → (P (.mk s) ↔ P (.mk t))) :
    (fullSubcategory Y P : SSet.{u}).KanComplex := by
  rw [fullSubcategory_eq_componentSubcomplex hP]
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
