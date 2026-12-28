module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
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

/-- Higher Algebra, Remark 1.2.3.23. The Alexander–Whitney maps of a multi-additive functor depend
on the order of the variables. The source does not say how the maps for two orders are compared.
Here the comparison is made precise, and it is determined exactly when the maps differ. The
isomorphism `τ`, the exact criterion and the example of the tensor product are additions to the
source. The criterion is relative to `τ`, not to every possible isomorphism of the two targets.

Let `σ` be a permutation of the `n` variables. Let `G` be a multi-additive functor of the variables
in the new order `A (σ 0), A (σ 1), …`, and let `F` be the same functor of the variables in the old
order. So `F` sends a family `X` to the value of `G` on the family of the `X (σ i)`. Every functor
in the old order arises in this way up to isomorphism. Both functors have the same composite with
simplicial objects `X i`. Let `T` with `ι` and `Tσ` with `ισ` be the extensions of `F` and `G` to
complexes, described as in Remark 1.2.3.21. The normalized complexes `N`, `NB`, the projections `V`,
`VB` and the block inclusions `α` are as in Construction 1.2.3.22. The claims are as follows.
* The targets for the two orders are canonically isomorphic. The isomorphism `τ K` of chain
  complexes sends the summand of `p` to the summand of the reordered family of degrees by the
  identity with the Koszul sign. The exponent of the sign is the sum of the products
  `p (σ i) * p (σ j)` over all pairs of variables whose order is reversed, that is, over `i < j`
  with `σ j < σ i`. This formula determines `τ K`.
* The Alexander–Whitney maps exist for both orders. They are `a` and `b` for the old order and `aσ`
  and `bσ` for the new order. The first of each pair is the unnormalized map, given by its formula.
  The second is the normalized map, given by its square, which determines it.
* Let `σ` be different from the identity. Then `a` followed by `τ` equals `aσ` for all simplicial
  objects `X` if and only if all values of `F` are zero. The same holds for `b` and `bσ`. So the
  maps depend on the order as soon as `F` is not zero.
* The tensor product of abelian groups is a multi-additive functor of two variables with a nonzero
  value. So it satisfies the assumptions above for the exchange of the two variables, and the case
  where the order matters does occur.

Read literally, the printed remark fails for `F = 0`, and for `n ≤ 1`, where there is only one
order. The conditions `σ ≠ 1` and `F` not zero are exactly what is needed.

Nonnegatively graded complexes are taken as `ChainComplex _ ℕ`. Additivity of a category is read as
a `Preadditive` structure and finite biproducts. Abelian groups are `ModuleCat ℤ`. -/
def alexanderWhitneyOrder : Prop :=
  (∀ (n : ℕ) (A : Fin n → Type u) [∀ i, Category.{v} (A i)] [∀ i, Preadditive (A i)]
    [∀ i, HasFiniteBiproducts (A i)] [∀ i, IsIdempotentComplete (A i)]
    (B : Type u') [Category.{v'} B] [Preadditive B] [HasFiniteBiproducts B]
    [IsIdempotentComplete B] (σ : Equiv.Perm (Fin n))
    (G : (∀ i, A (σ i)) ⥤ B),
    (∀ (i : Fin n) (X : ∀ j, A (σ j)), PreservesFiniteCoproducts
      (Functor.pi' (fun j => if h : i = j then h ▸ 𝟭 (A (σ i)) else
        (Functor.const (A (σ i))).obj (X j)) ⋙ G)) →
    let F : (∀ i, A i) ⥤ B := Functor.pi' (fun i => Pi.eval A (σ i)) ⋙ G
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
    let δσ (K : ∀ i, ChainComplex (A (σ i)) ℕ) (p : Fin n → ℕ) (i : Fin n) :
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
    ∀ (Tσ : (∀ i, ChainComplex (A (σ i)) ℕ) ⥤ ChainComplex B ℕ)
      (ισ : ∀ (K : ∀ i, ChainComplex (A (σ i)) ℕ) (m : ℕ) (p : Fin n → ℕ), ∑ i, p i = m →
        (G.obj (fun i => (K i).X (p i)) ⟶ (Tσ.obj K).X m)),
      (∀ (K : ∀ i, ChainComplex (A (σ i)) ℕ) (m : ℕ),
        Nonempty (IsColimit (Cofan.mk ((Tσ.obj K).X m)
          fun p : {p : Fin n → ℕ // ∑ i, p i = m} => ισ K m p.1 p.2))) →
      (∀ (K : ∀ i, ChainComplex (A (σ i)) ℕ) (m : ℕ) (p : Fin n → ℕ) (hp : ∑ i, p i = m + 1),
        ισ K (m + 1) p hp ≫ (Tσ.obj K).d (m + 1) m =
          ∑ i, if h : ∑ j, Function.update p i (p i - 1) j = m then
              (-1 : ℤ) ^ (∑ j with j < i, p j) •
                G.map (δσ K p i) ≫ ισ K m (Function.update p i (p i - 1)) h
            else 0) →
      (∀ (K L : ∀ i, ChainComplex (A (σ i)) ℕ) (f : K ⟶ L) (m : ℕ) (p : Fin n → ℕ)
          (hp : ∑ i, p i = m),
        ισ K m p hp ≫ (Tσ.map f).f m = G.map (fun i => (f i).f (p i)) ≫ ισ L m p hp) →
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
      ∃ τ : ∀ K : ∀ i, ChainComplex (A i) ℕ, T.obj K ≅ Tσ.obj fun i => K (σ i),
        (∀ (K : ∀ i, ChainComplex (A i) ℕ) (m : ℕ) (p : Fin n → ℕ) (hp : ∑ i, p i = m),
          ι K m p hp ≫ (τ K).hom.f m =
            (-1 : ℤ) ^ (∑ x : Fin n × Fin n with x.1 < x.2 ∧ σ x.2 < σ x.1,
                p (σ x.1) * p (σ x.2)) •
              ισ (fun i => K (σ i)) m (fun i => p (σ i)) ((Equiv.sum_comp σ p).trans hp)) ∧
        ∃ (a : ∀ X : ∀ i, SimplicialObject (A i),
            (AlgebraicTopology.alternatingFaceMapComplex B).obj (Functor.pi' X ⋙ F) ⟶
              T.obj fun i => (AlgebraicTopology.alternatingFaceMapComplex (A i)).obj (X i))
          (aσ : ∀ X : ∀ i, SimplicialObject (A i),
            (AlgebraicTopology.alternatingFaceMapComplex B).obj (Functor.pi' X ⋙ F) ⟶
              Tσ.obj fun i => (AlgebraicTopology.alternatingFaceMapComplex (A (σ i))).obj (X (σ i)))
          (b : ∀ X : ∀ i, SimplicialObject (A i),
            NB.obj (Functor.pi' X ⋙ F) ⟶ T.obj fun i => (N i).obj (X i))
          (bσ : ∀ X : ∀ i, SimplicialObject (A i),
            NB.obj (Functor.pi' X ⋙ F) ⟶ Tσ.obj fun i => (N (σ i)).obj (X (σ i))),
          (∀ X m, (a X).f m = ∑ p ∈ (Finset.Nat.antidiagonalTuple n m).attach,
            F.map (fun i => (X i).map (α m p.1 (Finset.Nat.mem_antidiagonalTuple.1 p.2) i).op) ≫
              ι (fun i => (AlgebraicTopology.alternatingFaceMapComplex (A i)).obj (X i))
                m p.1 (Finset.Nat.mem_antidiagonalTuple.1 p.2)) ∧
          (∀ X m, (aσ X).f m = ∑ p ∈ (Finset.Nat.antidiagonalTuple n m).attach,
            G.map (fun i => (X (σ i)).map
              (α m p.1 (Finset.Nat.mem_antidiagonalTuple.1 p.2) i).op) ≫
                ισ (fun i => (AlgebraicTopology.alternatingFaceMapComplex (A (σ i))).obj (X (σ i)))
                  m p.1 (Finset.Nat.mem_antidiagonalTuple.1 p.2)) ∧
          (∀ X, VB.app (Functor.pi' X ⋙ F) ≫ b X = a X ≫ T.map fun i => (V i).app (X i)) ∧
          (∀ X, VB.app (Functor.pi' X ⋙ F) ≫ bσ X =
            aσ X ≫ Tσ.map fun i => (V (σ i)).app (X (σ i))) ∧
          (σ ≠ 1 →
            ((∀ X, a X ≫ (τ _).hom = aσ X) ↔ ∀ Y, IsZero (F.obj Y)) ∧
            ((∀ X, b X ≫ (τ _).hom = bσ X) ↔ ∀ Y, IsZero (F.obj Y)))) ∧
  let P : (∀ _ : Fin 2, ModuleCat.{0} ℤ) ⥤ ModuleCat.{0} ℤ :=
    Functor.prod' (Pi.eval _ 0) (Pi.eval _ 1) ⋙ MonoidalCategory.tensor (ModuleCat ℤ)
  (∀ (i : Fin 2) (X : ∀ _ : Fin 2, ModuleCat.{0} ℤ), PreservesFiniteCoproducts
    (Functor.pi' (fun j => if i = j then 𝟭 (ModuleCat ℤ) else
      (Functor.const (ModuleCat ℤ)).obj (X j)) ⋙ P)) ∧
  ¬ IsZero (P.obj fun _ => ModuleCat.of ℤ ℤ)

end HASpec
