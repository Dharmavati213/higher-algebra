module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.MooreComplex

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Proposition 1.2.3.17. Let `X` be a simplicial object of an abelian category
`A`. The canonical maps `u` and `v` between the normalized complex of `X` and the unnormalized
complex of `X` are quasi-isomorphisms of chain complexes.

The source has two descriptions of the normalized complex of an abelian category. Remark 1.2.3.15
compares them. The proposition is stated for both.
* First let `N` be a quasi-inverse of the Dold–Kan construction `DK`, given with an isomorphism `e`
  from `N ⋙ DK` to the identity. The maps `u` and `v` are those of Remarks 1.2.3.15 and 1.2.3.16.
  In degree `n` they are the inclusion of the summand of `DK_n(N X)` that belongs to the identity
  map of `[n]` and the projection to it, composed with the isomorphism `DK_n(N X) ≅ X_n` given by
  `e`. These formulas determine the chain maps.
* Then let `N X` be the complex of Definition 1.2.3.9, whose terms are subobjects of the `X_n`. The
  map `u` is the inclusion, which is Mathlib's `inclusionOfMooreComplexMap`. The map `v` is the
  chain map that vanishes on the images of all degeneracies and is a left inverse of `u`. Only one
  map has these two properties, since every `X_n` is the sum of the image of `u` and the images of
  the degeneracies.

The functor `DK` is Mathlib's `AlgebraicTopology.DoldKan.Γ₀`, and the summands are those of its
splitting. The unnormalized complex is Mathlib's `alternatingFaceMapComplex`. The functor of
Definition 1.2.3.9 is Mathlib's `normalizedMooreComplex`. The degeneracy `s_i` is `X.σ i`.
Complexes over the integers that vanish in negative degrees are replaced by `ChainComplex A ℕ`. -/
def normalizedQuasiIso : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] (X : SimplicialObject A),
    let DK : ChainComplex A ℕ ⥤ SimplicialObject A := AlgebraicTopology.DoldKan.Γ₀
    let C : ChainComplex A ℕ := (AlgebraicTopology.alternatingFaceMapComplex A).obj X
    (∀ (N : SimplicialObject A ⥤ ChainComplex A ℕ) (e : N ⋙ DK ≅ 𝟭 (SimplicialObject A)),
      ∃ (u : N.obj X ⟶ C) (v : C ⟶ N.obj X),
        (∀ n, u.f n =
          ((AlgebraicTopology.DoldKan.Γ₀.splitting (N.obj X)).cofan (op ⦋n⦌)).inj
              (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) ≫
            (e.hom.app X).app (op ⦋n⦌)) ∧
        (∀ n, v.f n =
          (e.inv.app X).app (op ⦋n⦌) ≫
            (AlgebraicTopology.DoldKan.Γ₀.splitting (N.obj X)).πSummand
              (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))) ∧
        QuasiIso u ∧ QuasiIso v) ∧
    QuasiIso (AlgebraicTopology.inclusionOfMooreComplexMap X) ∧
    ∃ v : C ⟶ (AlgebraicTopology.normalizedMooreComplex A).obj X,
      (∀ (n : ℕ) (i : Fin (n + 1)), X.σ i ≫ v.f (n + 1) = 0) ∧
      AlgebraicTopology.inclusionOfMooreComplexMap X ≫ v = 𝟙 _ ∧
      QuasiIso v

end HASpec
