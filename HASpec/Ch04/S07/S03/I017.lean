module

public import HASpec.Ch04.S07.S03.I005
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

@[expose] public section

open CategoryTheory Opposite SSet
open HigherToposTheory (AdjunctionUnitTransformation IsColimitDiagram IsEquivalenceEdge
  IsQuasicategoryLeftAdjoint simplexCategoryNerve simplicialJoinInl simplicialRightCone)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsFullyFaithful)
open SSet.HomotopyCategory (homMk)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 4.7.3.17 (p. 690). In the situation of Corollary 4.7.3.16, condition (5)
can be replaced by a condition that looks weaker: for every object `d` of `D` the edge
`G'(α_d) : G'(F'(d)) ⟶ G'(U(F(d))) ≃ G(F(d))` is an equivalence in `D`.

The data and the conditions (1) to (4) are those of `monadicComparisonFullyFaithful`. The triangle
commutes up to the natural equivalence `θ`, the units `η` and `η'` give the two adjunctions, and
`IsInduced d α` says that `α : F'(d) ⟶ U(F(d))` is an edge `α_d` induced by the unit
`d ⟶ G(F(d)) ≃ G'(U(F(d)))`. Such an `α` exists and is unique up to homotopy.

The statement has two clauses, which together say that (5) can be replaced:
(a) under (1) to (4), the condition (5) is equivalent to the new condition;
(b) under (1) to (4) and the new condition, the conclusions of the corollary hold. So `U` has a
fully faithful left adjoint, and `U` is an equivalence if and only if `G` is conservative.

The new condition is stated for the edge `G'(α) : G'(F'(d)) ⟶ G'(U(F(d)))`. The book writes
`G(F(d))` for the target. The two differ by the component of `θ` at `F(d)`, which is an
equivalence. -/
def monadicComparisonWeakerCondition : Prop :=
  let IsConservative {X Y : SSet.{u}} (P : X ⟶ Y) : Prop :=
    ∀ f : (Δ[1] : SSet.{u}) ⟶ X, IsEquivalenceEdge f ↔ IsEquivalenceEdge (f ≫ P)
  let HasSplitColimits {X Y : SSet.{u}} (P : X ⟶ Y) : Prop :=
    ∀ V : (simplexCategoryNerve.{u}).op ⟶ X,
      (∃ W : negInfIndex.{u} ⟶ Y, negInfOrdinaryIncl.{u} ≫ W = V ≫ P) →
        (∃ q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ X,
          simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ q = V ∧
            IsColimitDiagram q) ∧
        ∀ q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ X,
          simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ q = V →
            IsColimitDiagram q → IsColimitDiagram (q ≫ P)
  ∀ (C C' D : SSet.{u}) [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    (U : C ⟶ C') (G : C ⟶ D) (G' : C' ⟶ D) (θ : SSet.Homotopy G (U ≫ G'))
    (F : D ⟶ C) (F' : D ⟶ C') (η : AdjunctionUnitTransformation F G)
    (η' : AdjunctionUnitTransformation F' G'),
    let θAt (c : C _⦋0⦌) : D.Edge (G.app (op ⦋0⦌) c) (G'.app (op ⦋0⦌) (U.app (op ⦋0⦌) c)) :=
      Edge.ofSimplicialObjectHomotopy θ.toSimplicialObjectHomotopy c
    let IsInduced (d : D _⦋0⦌)
        (α : C'.Edge (F'.app (op ⦋0⦌) d) (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) d))) : Prop :=
      homMk (η'.component d) ≫ homMk (α.map G') =
        homMk (η.component d) ≫ homMk (θAt (F.app (op ⦋0⦌) d))
    (∀ c, IsIso (homMk (θAt c))) →
    η.IsUnit → η'.IsUnit →
    HasSplitColimits G → HasSplitColimits G' →
    IsConservative G' →
      ((∀ d, ∃ α, IsInduced d α ∧ IsIso (homMk α)) ↔
        ∀ d, ∃ α, IsInduced d α ∧ IsIso (homMk (α.map G'))) ∧
      ((∀ d, ∃ α, IsInduced d α ∧ IsIso (homMk (α.map G'))) →
        (∃ T : C' ⟶ C, IsQuasicategoryLeftAdjoint T U ∧ IsFullyFaithful T) ∧
        (IsCategoricalEquivalence U ↔ IsConservative G))

end HASpec
