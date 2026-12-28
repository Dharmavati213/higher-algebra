module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.AlgebraicTopology.MooreComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Notation 1.2.3.10. The chain complexes `C(K)` and `N(K)` of a simplicial set
`K`, and its homology.

The simplicial abelian group `ℤK` is `K` followed by the free abelian group functor. The complexes
`C(K)` and `N(K)` are the unnormalized and the normalized chain complex of `ℤK`. These are
Mathlib's `alternatingFaceMapComplex` and `normalizedMooreComplex`. Definitions 1.2.3.8 and 1.2.3.9
compare them with the printed ones. There are four claims.
* The group `C_n(K)` is the free abelian group on `K_n`. The differential sends a simplex `x` to the
  sum of the `(-1)^i d_i x`.
* Mathlib's map from `N(K)` to `C(K)` is a monomorphism of chain complexes. Its image is everything
  in degree `0`. In degree `n + 1` it consists of the chains `c` with `d_i c = 0` for all `i ≥ 1`.
  So `N(K)` is a subcomplex of `C(K)`.
* The homology of `K` is the homology of `C(K)`. Mathlib defines the homology of `K` with
  coefficients in `ℤ` by a complex `K.chainComplex` whose terms are coproducts of copies of `ℤ`.
  There is exactly one natural isomorphism from this complex to `C(K)` that sends the generator of
  the copy of `ℤ` that belongs to a simplex `x` to the basis element `x`. So the homology groups are
  isomorphic, and the statement records this too.
* The inclusion of `N(K)` in `C(K)` induces isomorphisms on all homology groups.

The simplicial sets and the groups lie in the same arbitrary universe, so `ℤ` is lifted to it.
Complexes that vanish in negative degrees are replaced by `ChainComplex AddCommGrpCat ℕ`. -/
def simplicialChains : Prop :=
  let F : SSet.{u} ⥤ SimplicialObject AddCommGrpCat.{u} :=
    (SimplicialObject.whiskering _ _).obj AddCommGrpCat.free
  let C : SSet.{u} ⥤ ChainComplex AddCommGrpCat.{u} ℕ :=
    F ⋙ AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat
  let N : SSet.{u} ⥤ ChainComplex AddCommGrpCat.{u} ℕ :=
    F ⋙ AlgebraicTopology.normalizedMooreComplex AddCommGrpCat
  let incl (K : SSet.{u}) : N.obj K ⟶ C.obj K :=
    AlgebraicTopology.inclusionOfMooreComplexMap (F.obj K)
  let Z : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
  (∀ (K : SSet.{u}) (n : ℕ),
    (C.obj K).X n = AddCommGrpCat.of (FreeAbelianGroup (K _⦋n⦌)) ∧
    ∀ x : K _⦋n + 1⦌, (C.obj K).d (n + 1) n (FreeAbelianGroup.of x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • FreeAbelianGroup.of (K.δ i x)) ∧
  (∀ K : SSet.{u}, Mono (incl K) ∧
    Function.Surjective ((incl K).f 0) ∧
    ∀ (n : ℕ) (c : F.obj K _⦋n + 1⦌),
      c ∈ Set.range ((incl K).f (n + 1)) ↔
        ∀ i : Fin (n + 1), (F.obj K).δ i.succ c = 0) ∧
  (∃! φ : (SSet.chainComplexFunctor AddCommGrpCat.{u}).obj Z ≅ C,
    ∀ (K : SSet.{u}) (n : ℕ) (x : K _⦋n⦌),
      (φ.hom.app K).f n (K.ιChainComplex (R := Z) x (ULift.up 1)) = FreeAbelianGroup.of x) ∧
  (∀ (K : SSet.{u}) (n : ℕ), Nonempty (K.homology Z n ≅ (C.obj K).homology n)) ∧
  ∀ (K : SSet.{u}) (n : ℕ), IsIso (HomologicalComplex.homologyMap (incl K) n)

end HASpec
