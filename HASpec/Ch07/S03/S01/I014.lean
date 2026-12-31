module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.FiniteSpaces.Defs
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.SlicePresentability

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open HigherAlgebra.Excision (excisiveFunctors)
open HigherAlgebra.FiniteSpaces (pointedFiniteSpaces)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 7.3.1.14 (September 2017, p. 1286).
Postcomposition by a functor preserving small filtered colimits between presentable
∞-categories preserves the equivalences detected by the excisive reflectors. The induced
functor on the tangent bundles of 7.3.1.10 is specified by its factorization up to natural
equivalence. The index shapes are small relative to `u` in the ambient universe `u + 1`. -/
@[expose] public def HASpec.tangentBundlePostcomposition : Prop :=
  let A : SSet.{u + 1} := pointedFiniteSpaces.{u}
  ∀ (C D : SSet.{u + 1}) [C.Quasicategory] [D.Quasicategory],
    IsPresentableQuasicategory.{u, u + 1} C → IsPresentableQuasicategory.{u, u + 1} D →
    ∀ f : C ⟶ D,
      (∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K], HigherToposTheory.IsFiltered K →
        ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ f)) →
      ∀ (L : (ihom A).obj C ⟶ (excisiveFunctors A C : SSet.{u + 1}))
        (L' : (ihom A).obj D ⟶ (excisiveFunctors A D : SSet.{u + 1})),
        IsQuasicategoryLeftAdjoint L (excisiveFunctors A C).ι →
        IsQuasicategoryLeftAdjoint L' (excisiveFunctors A D).ι →
          (∀ α : (Δ[1] : SSet.{u + 1}) ⟶ (ihom A).obj C,
            IsEquivalenceEdge (α ≫ L) → IsEquivalenceEdge (α ≫ (ihom A).map f ≫ L')) ∧
          ∃ T : (excisiveFunctors A C : SSet.{u + 1}) ⟶ (excisiveFunctors A D : SSet.{u + 1}),
            AreHomotopic (L ≫ T) ((ihom A).map f ≫ L')
