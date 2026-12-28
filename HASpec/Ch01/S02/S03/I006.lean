module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Example 1.2.3.6. The simplicial abelian group `ℤK` of a simplicial set `K`, and
the Dold–Kan construction of the complex `ℤ[n]`.

The simplicial abelian group `ℤK` is `K` followed by the free abelian group functor. So `(ℤK)_m` is
the free abelian group on the set `K_m`. There are three claims.
* The basis elements form a map of simplicial sets from `K` to `ℤK`. It is universal among the maps
  from `K` to simplicial abelian groups. So `ℤK` is the free simplicial abelian group on `K`.
* The inclusion of the boundary induces a monomorphism from `ℤ∂Δⁿ` to `ℤΔⁿ`. So the quotient
  `ℤΔⁿ / ℤ∂Δⁿ` makes sense. It is the cokernel of this map.
* Let `S` be a nonnegatively graded complex with an isomorphism `e : S_n ≃ ℤ` and `S_k = 0` for
  `k ≠ n`. Then there is exactly one isomorphism from `DK S` to `ℤΔⁿ / ℤ∂Δⁿ` that sends the
  generator of `DK_n(S)` to the class of the simplex `id : [n] → [n]` of `Δⁿ`. The generator is
  the element `e⁻¹(1)` in the summand `S_n` of `DK_n(S)` that belongs to the identity map of `[n]`.
  This makes the word canonical precise.

The printed `ℤ[n]` is such a complex `S`. The statement also says that one exists. The groups lie in
an arbitrary universe, so `S_n` is only isomorphic to `ℤ`. The functor `DK` is Mathlib's
`AlgebraicTopology.DoldKan.Γ₀`, and the summand is taken from its splitting. Construction 1.2.3.5
compares `DK` with the printed definition. Complexes over the integers that vanish in negative
degrees are replaced by `ChainComplex AddCommGrpCat ℕ`. -/
def doldKanSphere : Prop :=
  let F : SSet.{u} ⥤ SimplicialObject AddCommGrpCat.{u} :=
    (SimplicialObject.whiskering _ _).obj AddCommGrpCat.free
  let U : SimplicialObject AddCommGrpCat.{u} ⥤ SSet.{u} :=
    (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat)
  let DK : ChainComplex AddCommGrpCat.{u} ℕ ⥤ SimplicialObject AddCommGrpCat.{u} :=
    AlgebraicTopology.DoldKan.Γ₀
  (∀ K : SSet.{u}, ∃ η : K ⟶ U.obj (F.obj K),
    (∀ (m : ℕ) (x : K _⦋m⦌), η.app (op ⦋m⦌) x = FreeAbelianGroup.of x) ∧
    ∀ (A : SimplicialObject AddCommGrpCat.{u}) (f : K ⟶ U.obj A),
      ∃! g : F.obj K ⟶ A, η ≫ U.map g = f) ∧
  ∀ n : ℕ,
    let i : F.obj (∂Δ[n] : SSet.{u}) ⟶ F.obj Δ[n] := F.map (SSet.boundary n).ι
    Mono i ∧
    (∃ S : ChainComplex AddCommGrpCat.{u} ℕ,
      Nonempty (S.X n ≃+ ℤ) ∧ ∀ k, k ≠ n → IsZero (S.X k)) ∧
    ∀ (S : ChainComplex AddCommGrpCat.{u} ℕ) (e : S.X n ≃+ ℤ),
      (∀ k, k ≠ n → IsZero (S.X k)) →
      ∃! φ : DK.obj S ≅ cokernel i,
        φ.hom.app (op ⦋n⦌)
            (((AlgebraicTopology.DoldKan.Γ₀.splitting S).cofan (op ⦋n⦌)).inj
              (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) (e.symm 1)) =
          (cokernel.π i).app (op ⦋n⦌)
            (FreeAbelianGroup.of (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))

end HASpec
