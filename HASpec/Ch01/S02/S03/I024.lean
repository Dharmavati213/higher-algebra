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

/-- Higher Algebra, Remark 1.2.3.24. Let `F` be a multi-additive functor of `n` variables. The
Alexander–Whitney maps of Construction 1.2.3.22 are natural in the family of simplicial objects.

The functor `S` is composition with `F`. It sends a family `X` of simplicial objects to the
simplicial object with terms `F ((X i)_m)`, and it sends a family of simplicial maps to the values
of `F` on their components. The functor `C` takes the unnormalized complex in each variable. The
functor `T` with the inclusions `ι` is the extension of `F` to nonnegatively graded complexes,
described as in Remark 1.2.3.21. The maps `α m p i` are the block inclusions. The claims are as
follows.
* There is a natural transformation `a` from the unnormalized complex of `S X` to `T (C X)`, both
  as functors of the family `X`. In degree `m` it is the printed sum over all `p` with sum `m`.
* Let `N i` and `NB` be normalized chain complex functors, given as quasi-inverses of the Dold–Kan
  construction with isomorphisms `e i` and `eB`, and let `V i` and `VB` be the projections of
  Remark 1.2.3.16. Then there is a natural transformation `b` from `NB (S X)` to the value of `T` on
  the family of the `N i (X i)`. It makes the square of Construction 1.2.3.22 commute for every
  `X`. Since `VB` is a split epimorphism in each degree, this determines `b`, so `b X` is the
  normalized map.

This remark does not repeat the assumption that the categories are idempotent complete, and it is
not made here. It is only used in the source to obtain the functors `N i` and `NB`, which are given
here. The case `n = 0` is included. The unnormalized complex is Mathlib's
`alternatingFaceMapComplex`, and nonnegatively graded complexes are taken as `ChainComplex _ ℕ`.
Additivity of a category is read as a `Preadditive` structure and finite biproducts. -/
def alexanderWhitneyNatural : Prop :=
  ∀ (n : ℕ) (A : Fin n → Type u) [∀ i, Category.{v} (A i)] [∀ i, Preadditive (A i)]
    [∀ i, HasFiniteBiproducts (A i)]
    (B : Type u') [Category.{v'} B] [Preadditive B] [HasFiniteBiproducts B] (F : (∀ i, A i) ⥤ B),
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
    let S : (∀ i, SimplicialObject (A i)) ⥤ SimplicialObject B :=
      { obj := fun X => Functor.pi' X ⋙ F
        map := fun f => { app := fun k => F.map fun i => (f i).app k
                          naturality := fun k l g =>
                            (F.map_comp _ _).symm.trans <| Eq.trans
                              (congrArg F.map (funext fun i => (f i).naturality g))
                              (F.map_comp _ _) }
        map_id := fun X => NatTrans.ext (funext fun k => F.map_id _)
        map_comp := fun f g => NatTrans.ext (funext fun k => F.map_comp _ _) }
    let C := Functor.pi fun i => AlgebraicTopology.alternatingFaceMapComplex (A i)
    ∃ a : S ⋙ AlgebraicTopology.alternatingFaceMapComplex B ⟶ C ⋙ T,
      (∀ (X : ∀ i, SimplicialObject (A i)) (m : ℕ), (a.app X).f m =
        ∑ p ∈ (Finset.Nat.antidiagonalTuple n m).attach,
          F.map (fun i => (X i).map (α m p.1 (Finset.Nat.mem_antidiagonalTuple.1 p.2) i).op) ≫
            ι (C.obj X) m p.1 (Finset.Nat.mem_antidiagonalTuple.1 p.2)) ∧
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
        ∃ b : S ⋙ NB ⟶ Functor.pi N ⋙ T,
          ∀ X : ∀ i, SimplicialObject (A i),
            VB.app (S.obj X) ≫ b.app X = a.app X ≫ T.map fun i => (V i).app (X i)

end HASpec
