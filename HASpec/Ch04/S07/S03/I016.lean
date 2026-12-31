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

/-- Higher Algebra, Corollary 4.7.3.16 (pp. 689–690). Let `U : C ⟶ C'`, `G : C ⟶ D` and
`G' : C' ⟶ D` be functors of ∞-categories that form a commutative triangle. Assume:
(1) `G` and `G'` have left adjoints `F` and `F'`;
(2) every `G`-split simplicial object of `C` has a colimit in `C`, and `G` preserves it;
(3) every `G'`-split simplicial object of `C'` has a colimit in `C'`, and `G'` preserves it;
(4) `G'` is conservative;
(5) for every object `d` of `D` the edge `α_d : F'(d) ⟶ U(F(d))` induced by the unit
`d ⟶ G(F(d)) ≃ G'(U(F(d)))` is an equivalence.
Then `U` has a fully faithful left adjoint. Moreover, `U` is an equivalence of ∞-categories if and
only if `G` is conservative.

The triangle commutes up to a natural equivalence: `θ` is a natural transformation from `G` to
`U ≫ G'` (written `G' ∘ U` in the book) all of whose components are equivalences. A triangle that
commutes strictly is the special case where `θ` is constant. The adjunctions in (1) are given by
unit transformations `η` and `η'` with the universal property `IsUnit` of Higher Topos Theory
5.2.2.7. For given functors such an `η` exists if and only if `IsQuasicategoryLeftAdjoint F G`
holds. The corollary is stated for every choice of `F`, `F'`, `η`, `η'` and `θ`.

Condition (5) uses `IsInduced d α`: in the homotopy category of `D`, the unit `d ⟶ G'(F'(d))`
followed by `G'(α)` is the unit `d ⟶ G(F(d))` followed by the component of `θ` at `F(d)`. By the
universal property of `η'` such an `α` exists, and it is unique up to homotopy. So it does not
matter which one is taken.

Conditions (2) to (4) have the same form as in `barrBeckLurie` (Theorem 4.7.3.5). A simplicial
object `V` is `P`-split if `V ≫ P` extends along `N(Δ)ᵒᵖ ⟶ N(Δ₋∞)ᵒᵖ` (Definition 4.7.2.2). -/
def monadicComparisonFullyFaithful : Prop :=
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
    (∀ d, ∃ α, IsInduced d α ∧ IsIso (homMk α)) →
      (∃ T : C' ⟶ C, IsQuasicategoryLeftAdjoint T U ∧ IsFullyFaithful T) ∧
      (IsCategoricalEquivalence U ↔ IsConservative G)

end HASpec
