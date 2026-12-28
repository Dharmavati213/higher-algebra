module

public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.CategoryTheory.Idempotents.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.2.3.16, with the sentence after it. Let `A` be an idempotent complete
additive category and let `DK` be the Dold–Kan construction. The normalized chain complex functor
`N` is a quasi-inverse of `DK`, given with an isomorphism `e` from `N ⋙ DK` to the identity, as in
Remark 1.2.3.15.

The map `v X n : X_n ⟶ N_n(X)` is the isomorphism `X_n ≅ DK_n(N X)` given by `e`, followed by the
projection to the summand that belongs to the identity map of `[n]`. The map `u X n` in the other
direction is the one of Remark 1.2.3.15. It uses the inclusion of the same summand. The claims are
as follows.
* Exactly one surjective monotone map `[n + 1] → [n]` takes the value `i` at `i` and `i + 1`. It is
  `SimplexCategory.σ i`. The degeneracy `s_i` is the map `X.σ i` induced by it.
* The map `v X 0` is an isomorphism, since there are no degeneracies into degree `0`. The map
  `v X (n + 1)` is a cokernel of the map from the direct sum of `n + 1` copies of `X_n` with
  components `s_0, …, s_n`. In particular this cokernel exists.
* The maps `v X n` form an epimorphism of chain complexes `V` from the unnormalized complex of `X`
  to `N X`.
* The maps `u X n` form a chain map `U` in the other direction, and `U` followed by `V` is the
  identity of `N X`. The source states this directly after the remark.

Both chain maps are natural in `X`, which the source leaves implicit. All claims hold for every
choice of `N` and `e`. The functor `DK` is Mathlib's `AlgebraicTopology.DoldKan.Γ₀`, and the
summands are those of its splitting. The unnormalized complex is Mathlib's
`alternatingFaceMapComplex`. Complexes over the integers that vanish in negative degrees are
replaced by `ChainComplex A ℕ`. Additivity of `A` is read as a `Preadditive` structure and finite
biproducts. -/
def normalizedCokernel : Prop :=
  (∀ (n : ℕ) (i : Fin (n + 1)) (α : ⦋n + 1⦌ ⟶ ⦋n⦌),
    (Function.Surjective α.toOrderHom ∧
      α.toOrderHom i.castSucc = i ∧ α.toOrderHom i.succ = i) ↔ α = SimplexCategory.σ i) ∧
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]
      [IsIdempotentComplete A],
    let DK : ChainComplex A ℕ ⥤ SimplicialObject A := AlgebraicTopology.DoldKan.Γ₀
    ∀ (N : SimplicialObject A ⥤ ChainComplex A ℕ) (e : N ⋙ DK ≅ 𝟭 (SimplicialObject A)),
      let u (X : SimplicialObject A) (n : ℕ) : (N.obj X).X n ⟶ X _⦋n⦌ :=
        ((AlgebraicTopology.DoldKan.Γ₀.splitting (N.obj X)).cofan (op ⦋n⦌)).inj
            (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) ≫
          (e.hom.app X).app (op ⦋n⦌)
      let v (X : SimplicialObject A) (n : ℕ) : X _⦋n⦌ ⟶ (N.obj X).X n :=
        (e.inv.app X).app (op ⦋n⦌) ≫
          (AlgebraicTopology.DoldKan.Γ₀.splitting (N.obj X)).πSummand
            (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))
      (∀ X, IsIso (v X 0)) ∧
      (∀ X n, ∃ w : biproduct.desc (fun i : Fin (n + 1) => X.σ i) ≫ v X (n + 1) = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ (v X (n + 1)) w))) ∧
      ∃ (U : N ⟶ AlgebraicTopology.alternatingFaceMapComplex A)
        (V : AlgebraicTopology.alternatingFaceMapComplex A ⟶ N),
        (∀ X n, (U.app X).f n = u X n) ∧ (∀ X n, (V.app X).f n = v X n) ∧
        (∀ X, Epi (V.app X)) ∧ U ≫ V = 𝟙 N

end HASpec
