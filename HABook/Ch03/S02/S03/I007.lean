module

public import HASpec.Ch03.S02.S03.I007
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter6.UniversalColimits

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial Classical

universe u

namespace HABook

variable {I : Type u} {C : I → SSet.{u}} {A B K : SSet.{u}}

/-- Test a transported cone on the unary projections supplied by HA 2.1.2.12. -/
private theorem colimit_iff_projections [A.Quasicategory] [(∏ᶜ C).Quasicategory]
    (P : ∀ i, A ⟶ C i) (hP : categoricalEquivalences (Pi.lift P))
    (c : simplicialRightCone K ⟶ A) :
    IsColimitDiagram c ↔ ∀ i, IsColimitDiagram (c ≫ P i) := by
  rw [← isColimitDiagram_comp_iff_of_categoricalEquivalences hP c, isColimitDiagram_pi_iff]
  apply forall_congr'
  intro i
  exact iff_of_eq (congrArg (fun d : simplicialRightCone K ⟶ C i ↦ IsColimitDiagram d)
    ((Category.assoc c (Pi.lift P) (Pi.π C i)).trans
      (congrArg (fun f ↦ c ≫ f) (Pi.lift_comp_π P i))))

/-- For an active map with one output, transfer joint preservation along the
source product comparison and the homotopy defining its tensor functor. -/
private theorem colimit_of_tensor [A.Quasicategory] [B.Quasicategory]
    [(∏ᶜ C).Quasicategory] (P : ∀ i, A ⟶ C i) (hP : categoricalEquivalences (Pi.lift P))
    (G : (∏ᶜ C) ⟶ B) (L : A ⟶ B) (h : AreHomotopic (Pi.lift P ≫ G) L)
    (joint : ∀ d : simplicialRightCone K ⟶ ∏ᶜ C,
      IsColimitDiagram d → IsColimitDiagram (d ≫ G))
    (c : simplicialRightCone K ⟶ A) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ L) := by
  apply (isColimitDiagram_comp_iff_of_areHomotopic h c).mp
  apply Eq.mp (congrArg (fun d : simplicialRightCone K ⟶ B ↦ IsColimitDiagram d)
    (Category.assoc c (Pi.lift P) G))
  exact joint _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences hP c).mpr hc)

/-- HA 3.2.3.7 supplies all coordinates. HA 3.2.3.6 fixes only the others.
The apex of the input cone supplies the unused coordinate, even for empty fibers. -/
private theorem preserve_slice_of_total (G : (∏ᶜ C) ⟶ B) (i : I)
    (sep : ∀ (x : ∀ j, (C j) _⦋0⦌) (c : simplicialRightCone K ⟶ C i),
      IsColimitDiagram c → IsColimitDiagram (c ≫
        Pi.lift (fun j ↦ if h : j = i then eqToHom (congrArg C h.symm)
          else SSet.const (x j)) ≫ G))
    (x : ∀ j, j ≠ i → (C j) _⦋0⦌) (c : simplicialRightCone K ⟶ C i)
    (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ Pi.lift (fun j ↦ if h : j = i then eqToHom (congrArg C h.symm)
      else SSet.const (x j h)) ≫ G) := by
  let y : ∀ j, (C j) _⦋0⦌ := fun j ↦
    if e : j = i then e.symm ▸ c.app (op ⦋0⦌) (simplicialRightConeVertex K) else x j e
  have eq : (fun j ↦ if h : j = i then eqToHom (congrArg C h.symm)
      else (SSet.const (x j h) : C i ⟶ C j)) =
      (fun j ↦ if h : j = i then eqToHom (congrArg C h.symm)
        else (SSet.const (y j) : C i ⟶ C j)) := by
    funext j
    by_cases h : j = i
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h, y]
  rw [eq]
  exact sep y c hc

end HABook
