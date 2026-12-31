module

public import HASpec.Ch04.S07.S03.I005
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion

@[expose] public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsColimitDiagram IsEquivalenceEdge IsQuasicategoryLeftAdjoint
  colimitConeApex essentialImageProperty simplexCategoryNerve simplicialJoinInl
  simplicialRightCone)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 4.7.3.14 (p. 689). Let `F : C ⟶ D` be left adjoint to `G : D ⟶ C`,
and let `G` satisfy the conditions (1) and (2) of Theorem 4.7.3.5. Then every object `d` of `D` is
the colimit of a `G`-split simplicial object of `D` all of whose terms lie in the essential image
of `F`.

The two conditions have the same form as in `barrBeckLurie`:
(1) an edge of `D` is an equivalence if and only if its image under `G` is an equivalence in `C`;
(2) every `G`-split simplicial object `V` of `D` has a colimit diagram, and `G` carries every
colimit diagram that extends `V` to a colimit diagram.

A simplicial object `V : N(Δ)ᵒᵖ ⟶ D` is `G`-split if `V ≫ G` extends along
`N(Δ)ᵒᵖ ⟶ N(Δ₋∞)ᵒᵖ` (Definition 4.7.2.2). In the conclusion `q` is a colimit diagram with cone
point `d`. The cone point is equal to `d`, not only equivalent to it. This is no loss, since the
cone point of a colimit diagram can be replaced by any equivalent object. The simplicial object is
the restriction of `q` to `N(Δ)ᵒᵖ`, and `n` runs through all vertices of `N(Δ)ᵒᵖ`, that is,
through all objects `[n]`. An object of `D` lies in the essential image of `F` if it is isomorphic,
in the homotopy category of `D`, to `F(c)` for an object `c` of `C`. -/
def splitFreeResolutionExistence : Prop :=
  let IsSplitBy {X Y : SSet.{u}} (P : X ⟶ Y) (V : (simplexCategoryNerve.{u}).op ⟶ X) : Prop :=
    ∃ W : negInfIndex.{u} ⟶ Y, negInfOrdinaryIncl.{u} ≫ W = V ≫ P
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) (G : D ⟶ C),
    IsQuasicategoryLeftAdjoint F G →
    (∀ f : (Δ[1] : SSet.{u}) ⟶ D, IsEquivalenceEdge f ↔ IsEquivalenceEdge (f ≫ G)) →
    (∀ V : (simplexCategoryNerve.{u}).op ⟶ D, IsSplitBy G V →
      (∃ q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ D,
        simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ q = V ∧
          IsColimitDiagram q) ∧
      ∀ q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ D,
        simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ q = V →
          IsColimitDiagram q → IsColimitDiagram (q ≫ G)) →
    ∀ d : D _⦋0⦌, ∃ q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ D,
      IsColimitDiagram q ∧ colimitConeApex q = d ∧
        IsSplitBy G (simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ q) ∧
        ∀ n : (simplexCategoryNerve.{u}).op _⦋0⦌, essentialImageProperty F (HomotopyCategory.mk
          ((simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ q).app (op ⦋0⦌) n))

end HASpec
