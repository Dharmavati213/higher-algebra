module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.1.2.8 (p. 24). Let `C` be a pointed quasicategory for which the
suspension and loop functors are both defined. Then suspension is left adjoint to loops. The two
functors need not be inverse to one another.

The functors are those constructed before Remark 1.1.2.6. A suspension section `s` assigns to each
object a pushout square which starts at that object and has zero objects at the vertices 10 and
01, and the suspension functor of `s` is its value at the vertex 11. A loop section `t` assigns to
each object a pullback square which ends at that object and has zero objects there, and the loop
functor of `t` is its value at the vertex 00. The remark is read as a claim about every choice of
sections. This needs only that the sections exist, not that `C` has all cofibers and fibers.

Adjoint means adjoint in the sense of Higher Topos Theory, Definition 5.2.2.1. Both functors are
associated to one correspondence over the interval which is a cartesian and a cocartesian
fibration. The second clause gives a pointed quasicategory with both functors for which the
composites are not both equivalent to the identity.

The text after the remark, on mapping spaces and group structures, is not part of this item. -/
@[expose] public def HASpec.suspensionLoopAdjunction : Prop :=
  let Squares (C : SSet.{u}) : SSet.{u} := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
  let square {C : SSet.{u}} (S : (Squares C) _⦋0⦌) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    (SSet.functionSpaceVertexEquiv _ C).symm S
  let ZeroCorners {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))
  let SuspensionSection {C : SSet.{u}} (s : C ⟶ Squares C) : Prop :=
    s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, ZeroCorners (square (s.app _ x)) ∧ IsPushoutSquare (square (s.app _ x))
  let LoopSection {C : SSet.{u}} (t : C ⟶ Squares C) : Prop :=
    t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, ZeroCorners (square (t.app _ x)) ∧ IsPullbackSquare (square (t.app _ x))
  let suspension {C : SSet.{u}} (s : C ⟶ Squares C) : C ⟶ C :=
    s ≫ evalAtVertex (squareShapeVertex 1 1) C
  let loop {C : SSet.{u}} (t : C ⟶ Squares C) : C ⟶ C :=
    t ≫ evalAtVertex (squareShapeVertex 0 0) C
  (∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    ∀ s t : C ⟶ Squares C, SuspensionSection s → LoopSection t →
      IsQuasicategoryLeftAdjoint (suspension s) (loop t)) ∧
  ∃ (C : SSet.{u}) (_ : C.Quasicategory) (s t : C ⟶ Squares C),
    IsPointed C ∧ SuspensionSection s ∧ LoopSection t ∧
      ¬ (AreHomotopic (suspension s ≫ loop t) (𝟙 C) ∧
        AreHomotopic (loop t ≫ suspension s) (𝟙 C))
