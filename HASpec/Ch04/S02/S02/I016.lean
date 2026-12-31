module

public import HASpec.Ch04.S02.S02.I012

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 4.2.2.16 (p. 518). Let `p : C^⊗ ⟶ Assoc^⊗` be a fibration of
∞-operads and let `M` be an ∞-category that is weakly enriched over `C^⊗`. Let `A` be an algebra
object of `C` and let `A'` be its image in `Alg_{A∞}(C)`. Then `γ` (Remark 4.2.2.8) induces an
equivalence of ∞-categories between `LMod_A(M)` and `LMod^{A∞}_{A'}(M)`.

The printed arrow goes from `LMod^{A∞}_A(M)` to `LMod_A(M)`. Composition with `γ` goes in the other
direction, and its values are modules over `A'`, which is a map from `N(Δ)ᵒᵖ` and not from
`Assoc^⊗`. The map `θ` below is the one that `γ` induces, from `LMod_A(M)` to `LMod^{A∞}_{A'}(M)`.
Its homotopy inverse has the printed direction.

A weak enrichment (Definition 4.2.1.12) is a fibration of ∞-operads `q : O^⊗ ⟶ LM^⊗` with
isomorphisms `O^⊗ ×_{LM^⊗} Assoc^⊗ ≅ C^⊗` over `Assoc^⊗` and `O^⊗ ×_{LM^⊗} {m} ≅ M`. This is given
by the maps `j : C^⊗ ⟶ O^⊗` and `i : M ⟶ O^⊗` and the two pullback squares. The object `m` is
`(⟨1⟩, ⟨1⟩°)`.

An algebra object `A` is a section of `p` that is a map of ∞-operads. Its image `A'` is `Cut ≫ A`,
and the first conclusion says that `A'` is an `A∞`-algebra object of `C` (Variant 4.1.3.18). The
simplicial set `LModA` consists of the left modules whose restriction to `Assoc^⊗` is `A`, and
`LModAInfA'` consists of the `A∞`-modules whose restriction to `N(Δ)ᵒᵖ × {1}` is `A'`. They are
written as fibers of maps to `Fun(Assoc^⊗, O^⊗)` and `Fun(N(Δ)ᵒᵖ, O^⊗)`. These are the fibers over
`A` in `Alg(C)` and over `A'` in `Alg_{A∞}(C)`, because `Alg(C)` and `Alg_{A∞}(C)` are simplicial
subsets of the two simplicial sets of maps. -/
def leftModulesFiberComparison : Prop :=
  ∀ (C M O : SSet.{u}) [C.Quasicategory] [M.Quasicategory] [O.Quasicategory]
    (p : C ⟶ assocNerve.{u}) (q : O ⟶ lmNerve.{u}) (j : C ⟶ O) (i : M ⟶ O),
    IsOperadFibration assocProj.{u} p → IsOperadFibration lmProj.{u} q →
    IsPullback j p q assocToLMMap.{u} →
    IsPullback i (stdSimplex.isTerminalObj₀.from M) q
      (SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj 1, Set.univ⟩ : LMOperad.{u}))) →
    ∀ A : assocNerve.{u} ⟶ C, A ≫ p = 𝟙 _ →
      isOperadMap assocProj.{u} (p ≫ assocProj.{u}) A →
      let A' : deltaOpNerve.{u} ⟶ C := cutMap.{u} ≫ A
      let LModA : SSet.{u} := pullback
        (leftModulesInclusion q ≫ (pre assocToLMMap.{u}).app O) (functionSpaceDiagramPoint (A ≫ j))
      let LModAInfA' : SSet.{u} := pullback
        (aInfLeftModulesInclusion q ≫ (pre deltaOpInclOne.{u}).app O)
        (functionSpaceDiagramPoint (A' ≫ j))
      IsAInfAlgebra (p ≫ assocProj.{u}) A' ∧
      ∃ θ : LModA ⟶ LModAInfA',
        θ ≫ pullback.fst _ _ ≫ aInfLeftModulesInclusion q =
          pullback.fst _ _ ≫ leftModulesInclusion q ≫ (pre γMap.{u}).app O ∧
        IsCategoricalEquivalence θ

end HASpec
