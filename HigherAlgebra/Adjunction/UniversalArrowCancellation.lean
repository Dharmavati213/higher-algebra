module

public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Cancelling universal arrows in a triangle of functors

Let `G : C ⟶ D` agree with `U ≫ G'` up to a natural equivalence `θ`. If `d ⟶ G(c)` and
`d ⟶ G'(b)` are universal, the induced arrow `b ⟶ U(c)` is universal for `U`. Thus a left
adjoint to `U` can be computed on free objects before it is known to exist everywhere.

This is the corepresentability step for free modules in [Higher Algebra, Lemma 4.7.3.13
and Corollary 4.7.3.16](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=688).
-/

open CategoryTheory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Adjunction

variable {C B D : SSet.{u}} {U : C ⟶ B} {G : C ⟶ D} {G' : B ⟶ D}

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H
local notation "postHom" => eHomWhiskerLeft H

/-- The two paths from `Map(c,z)` to `Map(d,G'(U(z)))` agree in the homotopy category
of spaces. The bottom edge is postcomposition by the component of `θ` at `z`. -/
private theorem comparison_square (θ : SSet.Homotopy G (U ≫ G'))
    {d : D _⦋0⦌} {b : B _⦋0⦌} {c : C _⦋0⦌}
    (v : D.Edge d (G'.app (op ⦋0⦌) b)) (w : D.Edge d (G.app (op ⦋0⦌) c))
    (α : B.Edge b (U.app (op ⦋0⦌) c))
    (hα : homMk v ≫ homMk (α.map G') = homMk w ≫ homMk (atVertex θ c))
    (z : C _⦋0⦌) :
    (mapHom U c z ≫ preHom (eEdge α) (eVertex B (U.app (op ⦋0⦌) z))) ≫
        (mapHom G' b (U.app (op ⦋0⦌) z) ≫
          preHom (eEdge v) (eVertex D ((U ≫ G').app (op ⦋0⦌) z))) =
      (mapHom G c z ≫ preHom (eEdge w) (eVertex D (G.app (op ⦋0⦌) z))) ≫
        postHom (eVertex D d) (eEdge (atVertex θ z)) := by
  have hc : eEdge v ≫ eEdge (α.map G') = eEdge w ≫ eEdge (atVertex θ c) := by
    rw [eEdge_eq, eEdge_eq, eEdge_eq, eEdge_eq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Functor.map_comp_assoc, hα]
  erw [Category.assoc, ← Category.assoc (preHom _ _), preHom_map G' α (U.app (op ⦋0⦌) z),
    Category.assoc, ← eHomWhiskerRight_comp, hc, eHomWhiskerRight_comp,
    ← Category.assoc, mapHom_comp, ← Category.assoc, ← mapHom_naturality,
    Category.assoc, eHom_whisker_exchange]
  exact (Category.assoc _ _ _).symm

variable [C.Quasicategory] [B.Quasicategory] [D.Quasicategory]

/-- Cancel a universal arrow for `G'` against one for `G ≃ U ≫ G'`. Only the triangle in
the homotopy category is needed, and the induced arrow need not be an equivalence. -/
public theorem isUniversalArrow_of_triangle (θ : SSet.Homotopy G (U ≫ G'))
    (hθ : ∀ z, IsIso (homMk (Edge.ofSimplicialObjectHomotopy θ.toSimplicialObjectHomotopy z)))
    {d : D _⦋0⦌} {b : B _⦋0⦌} {c : C _⦋0⦌}
    {v : D.Edge d (G'.app (op ⦋0⦌) b)} {w : D.Edge d (G.app (op ⦋0⦌) c)}
    (hv : IsUniversalArrow G' d b v) (hw : IsUniversalArrow G d c w)
    (α : B.Edge b (U.app (op ⦋0⦌) c))
    (hα : homMk v ≫ homMk (α.map G') =
      homMk w ≫ homMk (Edge.ofSimplicialObjectHomotopy θ.toSimplicialObjectHomotopy c)) :
    IsUniversalArrow U b c α := by
  intro z
  apply (isIso_universalMappingMap_iff_geometric U b c z α).2
  have h₁ : IsIso (mapHom G' b (U.app (op ⦋0⦌) z) ≫
      preHom (eEdge v) (eVertex D ((U ≫ G').app (op ⦋0⦌) z))) :=
    (isIso_universalMappingMap_iff_geometric G' d b (U.app (op ⦋0⦌) z) v).1
      (hv (U.app (op ⦋0⦌) z))
  have h₂ : IsIso (mapHom G c z ≫ preHom (eEdge w) (eVertex D (G.app (op ⦋0⦌) z))) :=
    (isIso_universalMappingMap_iff_geometric G d c z w).1 (hw z)
  have h₃ := (isIso_eEdge_iff (atVertex θ z)).2 (hθ z)
  have h₄ := isIso_postHom (eVertex D d) (eEdge (atVertex θ z))
  change IsIso (mapHom U c z ≫ preHom (eEdge α) (eVertex B (U.app (op ⦋0⦌) z)))
  apply (isIso_comp_right_iff _ (mapHom G' b (U.app (op ⦋0⦌) z) ≫
    preHom (eEdge v) (eVertex D ((U ≫ G').app (op ⦋0⦌) z)))).1
  erw [comparison_square θ v w α hα z]
  infer_instance

/-- The comparison at a free object is universal for `U`. This applies to the specific
edge in HA 4.7.3.16(5) before one uses that the edge is invertible. -/
public theorem isUniversalArrow_of_units (θ : SSet.Homotopy G (U ≫ G'))
    (hθ : ∀ z, IsIso (homMk (Edge.ofSimplicialObjectHomotopy θ.toSimplicialObjectHomotopy z)))
    {F : D ⟶ C} {F' : D ⟶ B} {η : AdjunctionUnitTransformation F G}
    {η' : AdjunctionUnitTransformation F' G'} (hη : η.IsUnit) (hη' : η'.IsUnit)
    (d : D _⦋0⦌) (α : B.Edge (F'.app (op ⦋0⦌) d) (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) d)))
    (hα : homMk (η'.component d) ≫ homMk (α.map G') =
      homMk (η.component d) ≫ homMk (Edge.ofSimplicialObjectHomotopy
        θ.toSimplicialObjectHomotopy (F.app (op ⦋0⦌) d))) :
    IsUniversalArrow U (F'.app (op ⦋0⦌) d) (F.app (op ⦋0⦌) d) α :=
  isUniversalArrow_of_triangle θ hθ (v := η'.component d) (w := η.component d)
    (hη' d) (hη d) α hα

/-- Construct a universal arrow for `U` on any free object `F'(d)`, with the induced
triangle. In HA 4.7.3.13 this is the comparison from a free module to the image of `F(d)`. -/
public theorem exists_universalArrow_of_units (θ : SSet.Homotopy G (U ≫ G'))
    (hθ : ∀ z, IsIso (homMk (Edge.ofSimplicialObjectHomotopy θ.toSimplicialObjectHomotopy z)))
    {F : D ⟶ C} {F' : D ⟶ B} {η : AdjunctionUnitTransformation F G}
    {η' : AdjunctionUnitTransformation F' G'} (hη : η.IsUnit) (hη' : η'.IsUnit)
    (d : D _⦋0⦌) :
    ∃ α : B.Edge (F'.app (op ⦋0⦌) d) (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) d)),
      homMk (η'.component d) ≫ homMk (α.map G') =
        homMk (η.component d) ≫ homMk (Edge.ofSimplicialObjectHomotopy
          θ.toSimplicialObjectHomotopy (F.app (op ⦋0⦌) d)) ∧
      IsUniversalArrow U (F'.app (op ⦋0⦌) d) (F.app (op ⦋0⦌) d) α := by
  obtain ⟨a, ha⟩ := (bijective_homMk_comp_map_of_universalArrow G' (η'.component d)
    (hη' d) (HomotopyCategory.mk (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) d)))).surjective
      (homMk (η.component d) ≫ homMk (atVertex θ (F.app (op ⦋0⦌) d)))
  obtain ⟨α, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom a
  exact ⟨α, ha, isUniversalArrow_of_units θ hθ hη hη' d α ha⟩

end HigherAlgebra.Adjunction
