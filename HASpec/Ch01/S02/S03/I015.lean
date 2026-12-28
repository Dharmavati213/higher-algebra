module

public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.MooreComplex
public import Mathlib.CategoryTheory.Idempotents.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.2.3.15. Let `A` be an idempotent complete additive category and let
`DK` be the Dold–Kan construction. The normalized chain complex functor `N` is a quasi-inverse of
`DK`. It is given here with an isomorphism `e` from `N ⋙ DK` to the identity.

The map `u X n : N_n(X) ⟶ X_n` is the inclusion of the summand of `DK_n(N X)` that belongs to the
identity map of `[n]`, followed by the isomorphism `DK_n(N X) ≅ X_n` given by `e`. The claims are
as follows.
* Such an `N` exists. For every `N` and `e` as above, `DK ⋙ N` is also isomorphic to the identity.
* The map `u X 0` is an isomorphism, since there are no faces to consider in degree `0`. The map
  `u X (n + 1)` is a kernel of the map to the direct sum of `n + 1` copies of `X_n` with components
  `d_1, …, d_{n + 1}`. In particular this kernel exists.
* Composition with `u X (n + 1)` is injective on maps from any object `Y`. Its image consists of
  the maps `φ : Y ⟶ X_{n + 1}` whose composites with `d_1, …, d_{n + 1}` are zero.
* The maps `u X n` form a monomorphism of chain complexes from `N X` to the unnormalized complex of
  `X`. It is natural in `X`, which the source leaves implicit.
* If `A` is abelian, then `N` is isomorphic to the functor of Definition 1.2.3.9. The isomorphism
  can be chosen so that `u` becomes the inclusion of the subobject `N_n(X)` of `X_n`.

All claims hold for every choice of `N` and `e`. The functor `DK` is Mathlib's
`AlgebraicTopology.DoldKan.Γ₀`, and the summand inclusion is taken from its splitting. The
unnormalized complex is Mathlib's `alternatingFaceMapComplex`. The functor of Definition 1.2.3.9 is
Mathlib's `normalizedMooreComplex`, with terms the subobjects `NormalizedMooreComplex.objX`. The
face `d_i` is `X.δ i`, and `i.succ` runs over `1, …, n + 1` as `i` runs over `Fin (n + 1)`.
Complexes over the integers that vanish in negative degrees are replaced by `ChainComplex A ℕ`.
Additivity of `A` is read as a `Preadditive` structure and finite biproducts. -/
def normalizedKernel : Prop :=
  (∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]
      [IsIdempotentComplete A],
    let DK : ChainComplex A ℕ ⥤ SimplicialObject A := AlgebraicTopology.DoldKan.Γ₀
    (∃ N : SimplicialObject A ⥤ ChainComplex A ℕ, Nonempty (N ⋙ DK ≅ 𝟭 _)) ∧
    ∀ (N : SimplicialObject A ⥤ ChainComplex A ℕ) (e : N ⋙ DK ≅ 𝟭 (SimplicialObject A)),
      let u (X : SimplicialObject A) (n : ℕ) : (N.obj X).X n ⟶ X _⦋n⦌ :=
        ((AlgebraicTopology.DoldKan.Γ₀.splitting (N.obj X)).cofan (op ⦋n⦌)).inj
            (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) ≫
          (e.hom.app X).app (op ⦋n⦌)
      Nonempty (DK ⋙ N ≅ 𝟭 (ChainComplex A ℕ)) ∧
      (∀ X, IsIso (u X 0)) ∧
      (∀ X n, ∃ w : u X (n + 1) ≫ biproduct.lift (fun i : Fin (n + 1) => X.δ i.succ) = 0,
        Nonempty (IsLimit (KernelFork.ofι (u X (n + 1)) w))) ∧
      (∀ X n (Y : A),
        Function.Injective (fun f : Y ⟶ (N.obj X).X (n + 1) => f ≫ u X (n + 1)) ∧
        ∀ φ : Y ⟶ X _⦋n + 1⦌,
          (∃ f : Y ⟶ (N.obj X).X (n + 1), f ≫ u X (n + 1) = φ) ↔
            ∀ i : Fin (n + 1), φ ≫ X.δ i.succ = 0) ∧
      ∃ U : N ⟶ AlgebraicTopology.alternatingFaceMapComplex A,
        (∀ X n, (U.app X).f n = u X n) ∧ ∀ X, Mono (U.app X)) ∧
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    let DK : ChainComplex A ℕ ⥤ SimplicialObject A := AlgebraicTopology.DoldKan.Γ₀
    ∀ (N : SimplicialObject A ⥤ ChainComplex A ℕ) (e : N ⋙ DK ≅ 𝟭 (SimplicialObject A)),
      ∃ a : N ≅ AlgebraicTopology.normalizedMooreComplex A, ∀ (X : SimplicialObject A) (n : ℕ),
        (a.hom.app X).f n ≫ (AlgebraicTopology.NormalizedMooreComplex.objX X n).arrow =
          ((AlgebraicTopology.DoldKan.Γ₀.splitting (N.obj X)).cofan (op ⦋n⦌)).inj
              (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) ≫
            (e.hom.app X).app (op ⦋n⦌)

end HASpec
