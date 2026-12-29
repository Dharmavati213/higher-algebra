module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (catInfinity ClassifiesCocartesianFibration IsCocartesianEdge
  IsCocartesianFibration IsLimitDiagram IsWeaklyContractible simplicialLeftCone uliftLeftConeIso)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark B.0.24. Let `f : X ⟶ S` be an inner fibration, let `K` be weakly
contractible and let `p : K◁ ⟶ S` be constant. Then conditions (5) and (6) of Definition B.0.19 hold
for `p`: the projection `X ×_S K◁ ⟶ K◁` is a coCartesian fibration that is classified by a limit
diagram, and every coCartesian section of it is an `f`-limit diagram in `X`.

Here `p` is one diagram of the pattern. Of the other conditions only (1) is assumed, so the
statement includes the case of an object that satisfies (1) to (4).

`cocartesian f b e k` says that the edge `(e, k)` of `X ×_S B` is coCartesian for the projection to
`B`. Here `b : B ⟶ S`, and `e` and `k` are edges of `X` and `B` with the same image in `S`.
`limitClassified q` says that `q` is classified by a limit diagram `χ`. The library predicate
`ClassifiesCocartesianFibration` is Definition HTT.3.3.2.2 for coCartesian fibrations, with values
in the ∞-category `catInfinity` of small ∞-categories. Its source is `K◁` lifted by one universe,
which `uliftLeftConeIso` identifies with the cone on the lift of `K`. A section of `X ×_S K◁` over
`K◁` is written as a map `s : K◁ ⟶ X` over `S`. It is coCartesian if every edge of `K◁` gives a
coCartesian edge of `X ×_S K◁`. -/
def constantWeaklyContractibleDiagrams : Prop :=
  let cocartesian {X S B : SSet.{u}} (f : X ⟶ S) (b : B ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X)
      (k : (Δ[1] : SSet.{u}) ⟶ B) : Prop :=
    ∃ w : e ≫ f = k ≫ b, IsCocartesianEdge (pullback.snd f b) (pullback.lift e k w)
  let limitClassified {K E : SSet.{u}} (q : E ⟶ simplicialLeftCone K) : Prop :=
    ∃ χ : simplicialLeftCone (SSet.uliftFunctor.{u + 1, u}.obj K) ⟶ catInfinity.{u},
      ClassifiesCocartesianFibration q ((uliftLeftConeIso.{u, u + 1} K).hom ≫ χ) ∧
        IsLimitDiagram χ
  let limitSections {X S K : SSet.{u}} (f : X ⟶ S) (p : simplicialLeftCone K ⟶ S) : Prop :=
    ∀ s : simplicialLeftCone K ⟶ X, s ≫ f = p → (∀ e, cocartesian f p (e ≫ s) e) →
      IsRelativeLimitDiagram f s
  ∀ (X S K : SSet.{u}) (f : X ⟶ S) (p : simplicialLeftCone K ⟶ S), InnerFibration f →
    IsWeaklyContractible K → (∃ s : S _⦋0⦌, p = SSet.const s) →
    IsCocartesianFibration (pullback.snd f p) ∧ limitClassified (pullback.snd f p) ∧
      limitSections f p

end HASpec
