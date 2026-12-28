module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

namespace HASpec

/-- Higher Algebra, Remark 1.2.3.21. Let `F` be a multi-additive functor of `n` variables, that
is, the functor of the `i`th variable with the other variables fixed preserves finite direct sums.
* If the complexes `K i` vanish in negative degrees, then `F` sends the family of the
  `(K i).X (p i)` to zero as soon as some `p i` is negative. Only finitely many families of
  nonnegative degrees have sum `m`. So the printed direct sum is finite in this case.
* There is a multi-additive functor `T` on nonnegatively graded complexes with the printed
  description. A functor `T'` has the printed description exactly when it is isomorphic to `T`.
* If `B` has countable coproducts, the same holds for complexes graded by all integers. The
  functor `F` is not assumed to preserve infinite coproducts.

The printed description of `T'` consists of inclusions `ι K m p`, one for each family of
complexes `K` and each family of degrees `p` with sum `m`. They have the following properties.
* They exhibit the term of degree `m` of `T' K` as the coproduct, over all `p` with sum `m`, of
  the values of `F` on the families `(K i).X (p i)`.
* The map `δ K p i` is the differential of `K i` in the `i`th place and the identity in the other
  places. It lowers the `i`th degree by one. The differential of `T' K` is given on the summand of
  `p` by the sum over `i` of the maps `F (δ K p i)` with sign `(-1) ^ (p 0 + … + p (i - 1))`.
* A family of chain maps acts summand by summand. The source leaves this action implicit.

Nonnegatively graded complexes are taken as `ChainComplex _ ℕ`. There the terms with `p i = 0` are
omitted from the sum. The condition on the sum of the degrees says exactly this, because
`p i - 1` is `0` for `p i = 0`. Additivity of a category is read as a `Preadditive` structure and
finite biproducts. The composition with `F` on simplicial objects, which the source introduces
after this remark, is only a notation and is not recorded here. -/
def multiAdditiveComplexes : Prop :=
  ∀ (n : ℕ) (A : Fin n → Type u) [∀ i, Category.{v} (A i)] [∀ i, Preadditive (A i)]
    [∀ i, HasFiniteBiproducts (A i)] (B : Type u') [Category.{v'} B] [Preadditive B]
    [HasFiniteBiproducts B] (F : (∀ i, A i) ⥤ B),
    (∀ (i : Fin n) (X : ∀ j, A j), PreservesFiniteCoproducts
      (Functor.pi' (fun j => if h : i = j then h ▸ 𝟭 (A i) else (Functor.const (A i)).obj (X j)) ⋙
        F)) →
    (∀ K : ∀ i, ChainComplex (A i) ℤ, (∀ i, ∀ k < 0, IsZero ((K i).X k)) →
      ∀ p : Fin n → ℤ, (∃ i, p i < 0) → IsZero (F.obj fun i => (K i).X (p i))) ∧
    (∀ m : ℤ, {p : Fin n → ℤ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = m}.Finite) ∧
    (let δ (K : ∀ i, ChainComplex (A i) ℕ) (p : Fin n → ℕ) (i : Fin n) :
          (fun j => (K j).X (p j)) ⟶ fun j => (K j).X (Function.update p i (p i - 1) j) :=
        fun j => if h : j = i then (K j).d _ _
          else ((K j).XIsoOfEq (Function.update_of_ne h _ _).symm).hom
      ∃ T : (∀ i, ChainComplex (A i) ℕ) ⥤ ChainComplex B ℕ,
        (∀ (i : Fin n) (K : ∀ j, ChainComplex (A j) ℕ), PreservesFiniteCoproducts
          (Functor.pi' (fun j => if h : i = j then h ▸ 𝟭 (ChainComplex (A i) ℕ)
            else (Functor.const (ChainComplex (A i) ℕ)).obj (K j)) ⋙ T)) ∧
        ∀ T' : (∀ i, ChainComplex (A i) ℕ) ⥤ ChainComplex B ℕ,
          (∃ ι : ∀ (K : ∀ i, ChainComplex (A i) ℕ) (m : ℕ) (p : Fin n → ℕ), ∑ i, p i = m →
              (F.obj (fun i => (K i).X (p i)) ⟶ (T'.obj K).X m),
            (∀ (K : ∀ i, ChainComplex (A i) ℕ) (m : ℕ),
              Nonempty (IsColimit (Cofan.mk ((T'.obj K).X m)
                fun p : {p : Fin n → ℕ // ∑ i, p i = m} => ι K m p.1 p.2))) ∧
            (∀ (K : ∀ i, ChainComplex (A i) ℕ) (m : ℕ) (p : Fin n → ℕ) (hp : ∑ i, p i = m + 1),
              ι K (m + 1) p hp ≫ (T'.obj K).d (m + 1) m =
                ∑ i, if h : ∑ j, Function.update p i (p i - 1) j = m then
                    (-1 : ℤ) ^ (∑ j with j < i, p j) •
                      F.map (δ K p i) ≫ ι K m (Function.update p i (p i - 1)) h
                  else 0) ∧
            ∀ (K L : ∀ i, ChainComplex (A i) ℕ) (f : K ⟶ L) (m : ℕ) (p : Fin n → ℕ)
                (hp : ∑ i, p i = m),
              ι K m p hp ≫ (T'.map f).f m = F.map (fun i => (f i).f (p i)) ≫ ι L m p hp) ↔
          Nonempty (T' ≅ T)) ∧
    (HasCountableCoproducts B →
      let δ (K : ∀ i, ChainComplex (A i) ℤ) (p : Fin n → ℤ) (i : Fin n) :
          (fun j => (K j).X (p j)) ⟶ fun j => (K j).X (Function.update p i (p i - 1) j) :=
        fun j => if h : j = i then (K j).d _ _
          else ((K j).XIsoOfEq (Function.update_of_ne h _ _).symm).hom
      ∃ T : (∀ i, ChainComplex (A i) ℤ) ⥤ ChainComplex B ℤ,
        (∀ (i : Fin n) (K : ∀ j, ChainComplex (A j) ℤ), PreservesFiniteCoproducts
          (Functor.pi' (fun j => if h : i = j then h ▸ 𝟭 (ChainComplex (A i) ℤ)
            else (Functor.const (ChainComplex (A i) ℤ)).obj (K j)) ⋙ T)) ∧
        ∀ T' : (∀ i, ChainComplex (A i) ℤ) ⥤ ChainComplex B ℤ,
          (∃ ι : ∀ (K : ∀ i, ChainComplex (A i) ℤ) (m : ℤ) (p : Fin n → ℤ), ∑ i, p i = m →
              (F.obj (fun i => (K i).X (p i)) ⟶ (T'.obj K).X m),
            (∀ (K : ∀ i, ChainComplex (A i) ℤ) (m : ℤ),
              Nonempty (IsColimit (Cofan.mk ((T'.obj K).X m)
                fun p : {p : Fin n → ℤ // ∑ i, p i = m} => ι K m p.1 p.2))) ∧
            (∀ (K : ∀ i, ChainComplex (A i) ℤ) (m : ℤ) (p : Fin n → ℤ) (hp : ∑ i, p i = m + 1),
              ι K (m + 1) p hp ≫ (T'.obj K).d (m + 1) m =
                ∑ i, (∑ j with j < i, p j).negOnePow •
                  F.map (δ K p i) ≫ ι K m (Function.update p i (p i - 1)) (by
                    have := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) p
                    rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
                    omega)) ∧
            ∀ (K L : ∀ i, ChainComplex (A i) ℤ) (f : K ⟶ L) (m : ℤ) (p : Fin n → ℤ)
                (hp : ∑ i, p i = m),
              ι K m p hp ≫ (T'.map f).f m = F.map (fun i => (f i).f (p i)) ≫ ι L m p hp) ↔
          Nonempty (T' ≅ T))

end HASpec
