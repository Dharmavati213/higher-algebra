module

public import Mathlib.AlgebraicTopology.MooreComplex

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe v u

namespace HASpec

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Higher Algebra, Definition 1.2.3.9. The normalized chain complex of a simplicial object of an
abelian category `A`.

First claim. For a map `j` into `X_{n + 1}`, the two printed descriptions agree. The map `j` is a
kernel of the map to the direct sum of `n + 1` copies of `X_n` with components `d_1, …, d_{n + 1}`
exactly when `j` is a monomorphism that represents the intersection of the kernels of these faces.

Second claim. A functor `N` from simplicial objects to nonnegatively graded chain complexes
satisfies the printed description exactly when it is isomorphic to Mathlib's
`normalizedMooreComplex`. In particular that functor satisfies it, so `d_0` does restrict to the
kernels and gives a functorial complex, and the description determines `N` up to isomorphism. The
printed description consists of maps `j X n : N_n(X) ⟶ X_n` with the following properties.
* In degree `n + 1` the map is a kernel as in the first claim. In degree `0` there are no faces, so
  the map is an isomorphism.
* The differential from degree `n + 1` to degree `n` is the restriction of `d_0`.
* A map of simplicial objects acts by restriction. The source leaves this action implicit.

The face `d_i` is Mathlib's `X.δ i`. Its source and target are `X_{n + 1}` and `X_n`, and `i.succ`
runs over the indices `1, …, n + 1` as `i` runs over `Fin (n + 1)`. Complexes that vanish in
negative degrees are replaced by `ChainComplex A ℕ`. -/
def normalizedComplex : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    let IsN (X : SimplicialObject A) (n : ℕ) {K : A} (j : K ⟶ X _⦋n + 1⦌) : Prop :=
      ∃ w : j ≫ biproduct.lift (fun i : Fin (n + 1) => X.δ i.succ) = 0,
        Nonempty (IsLimit (KernelFork.ofι j w))
    (∀ (X : SimplicialObject A) (n : ℕ) {K : A} (j : K ⟶ X _⦋n + 1⦌),
      IsN X n j ↔ ∃ _ : Mono j, Subobject.mk j =
        Finset.univ.inf fun i : Fin (n + 1) => kernelSubobject (X.δ i.succ)) ∧
    ∀ N : SimplicialObject A ⥤ ChainComplex A ℕ,
      (∃ j : ∀ (X : SimplicialObject A) (n : ℕ), (N.obj X).X n ⟶ X _⦋n⦌,
        (∀ X, IsIso (j X 0)) ∧
        (∀ X n, IsN X n (j X (n + 1))) ∧
        (∀ X n, (N.obj X).d (n + 1) n ≫ j X n = j X (n + 1) ≫ X.δ 0) ∧
        ∀ {X Y : SimplicialObject A} (f : X ⟶ Y) (n : ℕ),
          (N.map f).f n ≫ j Y n = j X n ≫ f.app (op ⦋n⦌)) ↔
      Nonempty (N ≅ AlgebraicTopology.normalizedMooreComplex A)

end HASpec
