module

public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.MooreComplex

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.2.3.11. The normalized complex of the Dold–Kan construction `DK K` of
a nonnegatively graded chain complex `K` in an abelian category is the complex `K`.

There are four claims.
* Let `α : [n + 1] → [k]` be a surjection with `k < n + 1`. There is an index `i ≠ 0` such that
  `α` stays surjective after composition with `β`, where `β` is the only injective monotone map
  `[n] → [n + 1]` whose image does not contain `i`. The source writes `n` for our `n + 1`. It
  assumes `k < n`, so its `n` is positive.
* The inclusion `s K n` of the summand `K_n` of `DK_n(K)` that belongs to the identity map of `[n]`
  is a monomorphism. As a subobject of `DK_n(K)` it is equal to `N_n(DK K)`.
* The face `d_0` of `DK K` restricts to the differential of `K` on these summands. The
  differential of the normalized complex is the restriction of `d_0`, so the isomorphisms
  `K_n ≅ N_n(DK K)` are compatible with the differentials.
* There is exactly one isomorphism of functors from the identity to `DK ⋙ N` whose component in
  degree `n`, followed by the inclusion of `N_n(DK K)` in `DK_n(K)`, is `s K n`. The source says
  that the isomorphism of complexes is canonical. We read this as naturality in `K`, which
  Lemma 1.2.3.12 uses.

The functor `DK` is Mathlib's `AlgebraicTopology.DoldKan.Γ₀`, and the summand is taken from its
splitting. The functor `N` is Mathlib's `normalizedMooreComplex`, with terms the subobjects
`NormalizedMooreComplex.objX`. These subobjects are the intersections of the kernels of the
faces of positive index. In degree `0` the subobject is the whole object. Complexes
that vanish in negative degrees are replaced by `ChainComplex A ℕ`. -/
def doldKanUnit : Prop :=
  (∀ {n k : ℕ} (α : ⦋n + 1⦌ ⟶ ⦋k⦌), Function.Surjective α.toOrderHom → k < n + 1 →
    ∃ i : Fin (n + 2), i ≠ 0 ∧ ∃ β : ⦋n⦌ ⟶ ⦋n + 1⦌,
      (∀ γ : ⦋n⦌ ⟶ ⦋n + 1⦌,
        Function.Injective γ.toOrderHom ∧ i ∉ Set.range γ.toOrderHom ↔ γ = β) ∧
      Function.Surjective (β ≫ α).toOrderHom) ∧
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    let DK : ChainComplex A ℕ ⥤ SimplicialObject A := AlgebraicTopology.DoldKan.Γ₀
    let N : SimplicialObject A ⥤ ChainComplex A ℕ := AlgebraicTopology.normalizedMooreComplex A
    let s (K : ChainComplex A ℕ) (n : ℕ) : K.X n ⟶ (DK.obj K) _⦋n⦌ :=
      ((AlgebraicTopology.DoldKan.Γ₀.splitting K).cofan (op ⦋n⦌)).inj
        (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))
    (∀ (K : ChainComplex A ℕ) (n : ℕ), ∃ _ : Mono (s K n),
      Subobject.mk (s K n) = AlgebraicTopology.NormalizedMooreComplex.objX (DK.obj K) n) ∧
    (∀ (K : ChainComplex A ℕ) (n : ℕ),
      s K (n + 1) ≫ (DK.obj K).δ 0 = K.d (n + 1) n ≫ s K n) ∧
    ∃! u : 𝟭 (ChainComplex A ℕ) ≅ DK ⋙ N, ∀ (K : ChainComplex A ℕ) (n : ℕ),
      (u.hom.app K).f n ≫
        (AlgebraicTopology.NormalizedMooreComplex.objX (DK.obj K) n).arrow = s K n

end HASpec
