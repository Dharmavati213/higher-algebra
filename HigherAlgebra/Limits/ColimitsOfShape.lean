module

public import HigherToposTheory.Chapter2.InfinityColimits

/-!
# Colimits of one shape in an ∞-category

For simplicial sets `K` and `C` we name two properties.

* `HasColimitsOfShape K C`: every diagram `K ⟶ C` extends to a colimit cone.
* `PreservesColimitsOfShape K F`: the map `F : C ⟶ D` sends colimit cones of shape `K` to colimit
  cones.

The shape of simplicial objects is `simplicialObjectShape`, the nerve of the opposite of the simplex
category. A colimit of this shape is a geometric realization.

The file also shows that the undercategory of a map to a terminal simplicial set is terminal
(`isTerminalSimplicialUndercategory`). With this, statements about relative undercategories give
statements about undercategories.

`HigherToposTheory` has the same two properties for a collection of shapes. They are
`AdmitsColimitsIndexedBy` and `PreservesColimitsIndexedBy` in `Chapter5.FreeCocompletionProperty`.
For one shape they would need a collection with one member in every statement. It also has
`FilteredDiagonalBaseChange.PreservesColimitsOfShape` in Chapter 7, which unfolds to the definition
here. We do not use these definitions, because their files import a large part of the theory of
presheaves and topoi, and this file should stay light.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

/-- Every diagram of shape `K` in `C` extends to a colimit cone. This is
`HigherToposTheory.AdmitsColimitsIndexedBy` for the collection with the single shape `K`. -/
def HasColimitsOfShape (K C : SSet.{u}) : Prop :=
  ∀ p : K ⟶ C, ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
    simplicialJoinInl K Δ[0] ≫ c = p ∧ IsColimitDiagram c

/-- The map `F` sends colimit cones of shape `K` to colimit cones. This unfolds to
`HigherToposTheory.FilteredDiagonalBaseChange.PreservesColimitsOfShape`. -/
def PreservesColimitsOfShape (K : SSet.{u}) {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ F)

/-- The shape of simplicial objects, the nerve of the opposite of the simplex category. The
universe lift `AsSmall` does not change objects and maps. -/
abbrev simplicialObjectShape : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)

/-- The undercategory of a map to a terminal simplicial set is terminal. -/
noncomputable def isTerminalSimplicialUndercategory {K T : SSet.{u}} (hT : IsTerminal T)
    (f : K ⟶ T) : IsTerminal (simplicialUndercategory f) := by
  refine IsTerminal.ofUniqueHom (fun Y ↦ (simplicialUndercategoryHomEquiv f Y).symm
    ⟨hT.from _, hT.hom_ext _ _⟩) fun Y a ↦ ?_
  apply (simplicialUndercategoryHomEquiv f Y).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (hT.hom_ext _ _)

end HigherAlgebra.Limits
