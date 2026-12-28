module

public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.MooreComplex

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Lemma 1.2.3.12. Let `A` be an abelian category, `DK` the Dold–Kan construction
and `N` the normalized chain complex functor. There is an isomorphism `u` from the identity functor
of nonnegatively graded chain complexes to `DK ⋙ N`, and it is the unit of an adjunction in which
`N` is right adjoint to `DK`.

The isomorphism is the one of Remark 1.2.3.11. For a complex `K` and a degree `n`, the component
`K_n ⟶ N_n(DK K)` followed by the inclusion of `N_n(DK K)` in `DK_n(K)` is the inclusion of the
summand `K_n` that belongs to the identity map of `[n]`. The inclusion of `N_n(DK K)` is a
monomorphism, so this condition determines `u`.

The functor `DK` is Mathlib's `AlgebraicTopology.DoldKan.Γ₀`, and the summand inclusion is taken
from its splitting. The functor `N` is Mathlib's `normalizedMooreComplex`, and its terms are the
subobjects `NormalizedMooreComplex.objX`. Definition 1.2.3.9 compares `N` with the printed one, and
Construction 1.2.3.5 does this for `DK`. -/
def normalizedAdjunction : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    let DK : ChainComplex A ℕ ⥤ SimplicialObject A := AlgebraicTopology.DoldKan.Γ₀
    let N : SimplicialObject A ⥤ ChainComplex A ℕ := AlgebraicTopology.normalizedMooreComplex A
    ∃ u : 𝟭 (ChainComplex A ℕ) ≅ DK ⋙ N,
      (∀ (K : ChainComplex A ℕ) (n : ℕ),
        (u.hom.app K).f n ≫
            (AlgebraicTopology.NormalizedMooreComplex.objX (DK.obj K) n).arrow =
          ((AlgebraicTopology.DoldKan.Γ₀.splitting K).cofan (op ⦋n⦌)).inj
            (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))) ∧
      ∃ adj : DK ⊣ N, adj.unit = u.hom

end HASpec
