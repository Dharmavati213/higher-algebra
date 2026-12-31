module

public import HASpec.Ch04.S02.S02.I017
public import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched
open HigherToposTheory (IsCocartesianFibration IsLocallyCocartesianFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 4.2.2.20 (p. 519). Let `q : O^⊗ ⟶ LM^⊗` be a coCartesian fibration of
∞-operads (Definition 2.1.2.13), so that `M = O_m` is left-tensored over the monoidal ∞-category
`C^⊗ = O^⊗_a`. Then the forgetful map `r : M^⊛ ⟶ C^⊛` is a locally coCartesian fibration.

`M^⊛` and `C^⊛` are those of Notation 4.2.2.17: `M^⊛` is `F.inertPart` for a simplicial set
`F : ModuleFamily q` with the universal property of `M̄^⊛`, and `C^⊛` is `algebraFamily q`. The
lemma is stated for every choice of `F`. The first two equations determine `r`: it is a map over
`N(Δ)ᵒᵖ`, and its composite with `C^⊛ ⟶ C^⊗ ⊆ O^⊗` is the restriction of the map
`M^⊛ × Δ¹ ⟶ O^⊗` to `M^⊛ × {1}`. Its existence is part of the claim. On vertices, `r` takes an
inert edge of `O^⊗` over `θ_n` to its target. -/
def moduleFamilyLocallyCocartesian : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ lmNerve.{u}),
    IsCocartesianFibration q → isInfinityOperad O (q ≫ lmProj.{u}) →
    ∀ F : ModuleFamily q,
      ∃ r : (F.inertPart : SSet.{u}) ⟶ algebraFamily q,
        r ≫ pullback.snd _ _ = F.inertPart.ι ≫ F.proj ∧
        r ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
          lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const delta1VertexOne.{u}) ≫
            F.toMap F.inertPart.ι ∧
        IsLocallyCocartesianFibration r

end HASpec
