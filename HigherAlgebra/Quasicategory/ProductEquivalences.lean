module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter7.CoproductHomotopyDimension

/-!
# Products of equivalences of quasicategories

A product of equivalences of quasicategories is an equivalence
(`categoricalEquivalences_piMap`). An inverse up to homotopy is the product of inverses up to
homotopy, because homotopies of maps to a product can be given on the factors.
-/

public section

open CategoryTheory Limits SSet
open HigherToposTheory (AreHomotopic areHomotopic_iff_functionSpaceIsoClass_eq)

universe u

namespace HigherAlgebra.Quasicategory

variable {ι : Type u}

/-- Homotopies between composites of factors give a homotopy between the composite of products and
the identity. -/
private theorem areHomotopic_piMap_comp_piMap {A B : ι → SSet.{u}}
    (hA : ∀ i, (A i).Quasicategory) (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ A i)
    (h : ∀ i, AreHomotopic (f i ≫ g i) (𝟙 _)) :
    AreHomotopic (Limits.Pi.map f ≫ Limits.Pi.map g) (𝟙 _) := by
  refine (HigherToposTheory.areHomotopic_pi_iff hA).2 fun i ↦ ?_
  rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, Category.id_comp]
  simpa only [Category.comp_id] using (h i).comp_left (Pi.π A i)

/-- A product of equivalences of quasicategories is an equivalence. -/
theorem categoricalEquivalences_piMap {A B : ι → SSet.{u}} [∀ i, (A i).Quasicategory]
    [∀ i, (B i).Quasicategory] {f : ∀ i, A i ⟶ B i} (h : ∀ i, categoricalEquivalences (f i)) :
    categoricalEquivalences (Limits.Pi.map f) := by
  have : (∏ᶜ A).Quasicategory := HigherToposTheory.quasicategory_pi_of_factors inferInstance
  have : (∏ᶜ B).Quasicategory := HigherToposTheory.quasicategory_pi_of_factors inferInstance
  choose g h₁ h₂ using fun i ↦ (categoricalEquivalences_iff_exists_inverse (f i)).1 (h i)
  simp only [← areHomotopic_iff_functionSpaceIsoClass_eq] at h₁ h₂
  exact (categoricalEquivalences_iff_exists_inverse _).2 ⟨Limits.Pi.map g,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (areHomotopic_piMap_comp_piMap inferInstance f g h₁),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (areHomotopic_piMap_comp_piMap inferInstance g f h₂)⟩

end HigherAlgebra.Quasicategory
