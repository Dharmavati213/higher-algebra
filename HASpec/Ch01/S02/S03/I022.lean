module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe v v' u u'

namespace HASpec

/-- Higher Algebra, Construction 1.2.3.22. Let `F` be a multi-additive functor of `n` variables
between idempotent complete additive categories, that is, the functor of the `i`th variable with
the other variables fixed preserves finite direct sums. Let `X i` be simplicial objects. The
composite of `F` with the family `X` is the simplicial object `Functor.pi' X ⋙ F`.

The data are as follows.
* The functor `T` is the extension of `F` to nonnegatively graded complexes, described as in
  Remark 1.2.3.21. The maps `ι K m p` exhibit the term of degree `m` as the direct sum of the values
  `F ((K i).X (p i))` over all `p` with sum `m`. The differential is the sum over `i` of the
  differentials `δ K p i` of the `i`th variable, with sign `(-1) ^ (p 0 + … + p (i - 1))`. A family
  of chain maps acts summand by summand. All claims hold for every such `T` and `ι`.
* The functors `N i` and `NB` are normalized chain complex functors, given as quasi-inverses of the
  Dold–Kan construction `Γ₀` with isomorphisms `e i` and `eB`, as in Remark 1.2.3.15.
* The chain maps `V i` and `VB` are the projections from the unnormalized to the normalized
  complexes, as in Remark 1.2.3.16. In each degree they are given by `e i` or `eB` and the
  projection to the summand of the identity map of `[m]`. That they are chain maps is a claim here.
* The map `α m p i : [p i] → [m]` sends `j` to `p 0 + … + p (i - 1) + j`. It is the inclusion of the
  `i`th block of the source.

The map `AW m` is the sum over all `p` with sum `m` of the maps `F (α_1^*, …, α_n^*)` into the
summand of `p`. The claims are as follows.
* The maps `AW m` form a chain map `a` from the unnormalized complex of `F (X)` to the value of `T`
  on the unnormalized complexes of the `X i`.
* There is a chain map `b` between the normalized versions. In each degree `m` the map `b.f m` is
  the unique map `c` for which the printed square commutes. Its vertical maps are the projection
  `VB` on the left and the value of `T` on the projections `V i` on the right.

For `n = 0` the only `p` is the empty family, with sum `0`. Then `AW 0` is the identity of the
single value of `F`, up to `ι`, and `AW m` is zero for `m > 0`. The claims hold in this case too.

The unnormalized complex is Mathlib's `alternatingFaceMapComplex`. Nonnegatively graded complexes
are taken as `ChainComplex _ ℕ`. The terms of the differential with `p i = 0` are omitted by the
condition on the sum of the degrees. Additivity of a category is read as a `Preadditive` structure
and finite biproducts. The categories `A i` share their universe levels. -/
def alexanderWhitney : Prop :=
  ∀ (n : ℕ) (A : Fin n → Type u) [∀ i, Category.{v} (A i)] [∀ i, Preadditive (A i)]
    [∀ i, HasFiniteBiproducts (A i)] [∀ i, IsIdempotentComplete (A i)]
    (B : Type u') [Category.{v'} B] [Preadditive B] [HasFiniteBiproducts B]
    [IsIdempotentComplete B] (F : (∀ i, A i) ⥤ B),
    (∀ (i : Fin n) (X : ∀ j, A j), PreservesFiniteCoproducts
      (Functor.pi' (fun j => if h : i = j then h ▸ 𝟭 (A i) else
        (Functor.const (A i)).obj (X j)) ⋙ F)) →
    let α (m : ℕ) (p : Fin n → ℕ) (hp : ∑ i, p i = m) (i : Fin n) : ⦋p i⦌ ⟶ ⦋m⦌ :=
      SimplexCategory.mkHom
        { toFun := fun j => ⟨(∑ k with k < i, p k) + j, by
            have h := Finset.sum_le_univ_sum_of_nonneg (f := p) (fun _ => Nat.zero_le _)
              (s := insert i (Finset.univ.filter (· < i)))
            rw [Finset.sum_insert (by simp), hp] at h
            omega⟩
          monotone' := fun j j' h => by
            have : (j : ℕ) ≤ j' := h
            exact Fin.mk_le_mk.2 (by omega) }
    let δ (K : ∀ i, ChainComplex (A i) ℕ) (p : Fin n → ℕ) (i : Fin n) :
        (fun j => (K j).X (p j)) ⟶ fun j => (K j).X (Function.update p i (p i - 1) j) :=
      fun j => if h : j = i then (K j).d _ _
        else ((K j).XIsoOfEq (Function.update_of_ne h _ _).symm).hom
    ∀ (T : (∀ i, ChainComplex (A i) ℕ) ⥤ ChainComplex B ℕ)
      (ι : ∀ (K : ∀ i, ChainComplex (A i) ℕ) (m : ℕ) (p : Fin n → ℕ), ∑ i, p i = m →
        (F.obj (fun i => (K i).X (p i)) ⟶ (T.obj K).X m)),
      (∀ (K : ∀ i, ChainComplex (A i) ℕ) (m : ℕ),
        Nonempty (IsColimit (Cofan.mk ((T.obj K).X m)
          fun p : {p : Fin n → ℕ // ∑ i, p i = m} => ι K m p.1 p.2))) →
      (∀ (K : ∀ i, ChainComplex (A i) ℕ) (m : ℕ) (p : Fin n → ℕ) (hp : ∑ i, p i = m + 1),
        ι K (m + 1) p hp ≫ (T.obj K).d (m + 1) m =
          ∑ i, if h : ∑ j, Function.update p i (p i - 1) j = m then
              (-1 : ℤ) ^ (∑ j with j < i, p j) •
                F.map (δ K p i) ≫ ι K m (Function.update p i (p i - 1)) h
            else 0) →
      (∀ (K L : ∀ i, ChainComplex (A i) ℕ) (f : K ⟶ L) (m : ℕ) (p : Fin n → ℕ)
          (hp : ∑ i, p i = m),
        ι K m p hp ≫ (T.map f).f m = F.map (fun i => (f i).f (p i)) ≫ ι L m p hp) →
    ∀ (N : ∀ i, SimplicialObject (A i) ⥤ ChainComplex (A i) ℕ)
      (e : ∀ i, N i ⋙ AlgebraicTopology.DoldKan.Γ₀ ≅ 𝟭 (SimplicialObject (A i)))
      (NB : SimplicialObject B ⥤ ChainComplex B ℕ)
      (eB : NB ⋙ AlgebraicTopology.DoldKan.Γ₀ ≅ 𝟭 (SimplicialObject B)),
    ∃ (V : ∀ i, AlgebraicTopology.alternatingFaceMapComplex (A i) ⟶ N i)
      (VB : AlgebraicTopology.alternatingFaceMapComplex B ⟶ NB),
      (∀ i (X : SimplicialObject (A i)) (m : ℕ), ((V i).app X).f m =
        ((e i).inv.app X).app (op ⦋m⦌) ≫
          (AlgebraicTopology.DoldKan.Γ₀.splitting ((N i).obj X)).πSummand
            (SimplicialObject.Splitting.IndexSet.id (op ⦋m⦌))) ∧
      (∀ (X : SimplicialObject B) (m : ℕ), (VB.app X).f m =
        (eB.inv.app X).app (op ⦋m⦌) ≫
          (AlgebraicTopology.DoldKan.Γ₀.splitting (NB.obj X)).πSummand
            (SimplicialObject.Splitting.IndexSet.id (op ⦋m⦌))) ∧
      ∀ X : ∀ i, SimplicialObject (A i),
        let C : ∀ i, ChainComplex (A i) ℕ :=
          fun i => (AlgebraicTopology.alternatingFaceMapComplex (A i)).obj (X i)
        let AW (m : ℕ) : F.obj (fun i => (X i) _⦋m⦌) ⟶ (T.obj C).X m :=
          ∑ p ∈ (Finset.Nat.antidiagonalTuple n m).attach,
            F.map (fun i => (X i).map (α m p.1 (Finset.Nat.mem_antidiagonalTuple.1 p.2) i).op) ≫
              ι C m p.1 (Finset.Nat.mem_antidiagonalTuple.1 p.2)
        (∃ a : (AlgebraicTopology.alternatingFaceMapComplex B).obj (Functor.pi' X ⋙ F) ⟶ T.obj C,
          ∀ m, a.f m = AW m) ∧
        ∃ b : NB.obj (Functor.pi' X ⋙ F) ⟶ T.obj fun i => (N i).obj (X i),
          ∀ (m : ℕ) (c : (NB.obj (Functor.pi' X ⋙ F)).X m ⟶
              (T.obj fun i => (N i).obj (X i)).X m),
            (VB.app (Functor.pi' X ⋙ F)).f m ≫ c = AW m ≫ (T.map fun i => (V i).app (X i)).f m ↔
              c = b.f m

end HASpec
