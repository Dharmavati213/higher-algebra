module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex

universe v u

namespace HASpec

/-- Higher Algebra, Definition 1.3.2.1. Let `A` be an additive category and let `M`, `N` be chain
complexes in `A`, that is objects of `ChainComplex A ℤ`, whose differentials lower the degree by
one. `Map M N p` is the printed product over all integers `n` of the groups `M.X n ⟶ N.X (n + p)`.
The printed formulas define `d` and `comp`. In diagrammatic order, `comp f g` is `g` followed
by `f`. The maps `XIsoOfEq` are the identifications of `N.X a` with `N.X b` for `a = b`. The
morphism `entry f i j` is the component of `f` from `M.X i` to `N.X j`, where `i + p = j`. It is
used to compare elements whose degrees are equal but written differently, such as `p + q - 1`
and `p - 1 + q`. The clauses say the following.
* The groups `Map M N p` with the maps `d` form a chain complex of abelian groups. In particular
  `d` is additive and `d (d f) = 0`.
* Composition is additive in each variable and satisfies the printed Leibniz rule.
* Composition is associative and the identity families are units. With the previous clauses these
  are all the conditions on a differential graded category over the integers in Definition 1.3.1.1.
* Regrading by `n ↦ -n` turns this structure into Mathlib's complex of cochains. An element of
  degree `p` becomes a cochain of degree `-p`, with the same differential and no extra sign.
  Mathlib writes composition in the opposite order.

The last clause is not in the source. Additivity of `A` is read as a `Preadditive` structure and
finite biproducts. -/
def mappingComplex : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
    let Map (M N : ChainComplex A ℤ) (p : ℤ) : Type v := ∀ n : ℤ, M.X n ⟶ N.X (n + p)
    let d {M N : ChainComplex A ℤ} {p : ℤ} (f : Map M N p) : Map M N (p - 1) := fun n =>
      f n ≫ N.d (n + p) (n + (p - 1)) -
        p.negOnePow • M.d n (n - 1) ≫ f (n - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let comp {M N P : ChainComplex A ℤ} {p q : ℤ} (f : Map N P p) (g : Map M N q) :
        Map M P (p + q) := fun n => g n ≫ f (n + q) ≫ (P.XIsoOfEq (by lia)).hom
    let one (M : ChainComplex A ℤ) : Map M M 0 := fun n => (M.XIsoOfEq (add_zero n).symm).hom
    let entry {M N : ChainComplex A ℤ} {p : ℤ} (f : Map M N p) (i j : ℤ) (h : i + p = j) :
        M.X i ⟶ N.X j := f i ≫ (N.XIsoOfEq h).hom
    let regrade (M : ChainComplex A ℤ) : CochainComplex A ℤ :=
      (ChainComplex.cochainComplexEquivalence A).functor.obj M
    let toCochain {M N : ChainComplex A ℤ} {p : ℤ} (f : Map M N p) :
        HomComplex.Cochain (regrade M) (regrade N) (-p) :=
      HomComplex.Cochain.mk fun i j _ => entry f (-i) (-j) (by lia)
    (∀ M N : ChainComplex A ℤ, ∃ (C : ChainComplex AddCommGrpCat.{v} ℤ)
      (e : ∀ p : ℤ, C.X p ≃+ (∀ n : ℤ, M.X n ⟶ N.X (n + p))),
      ∀ (p : ℤ) (x : C.X p), e (p - 1) (C.d p (p - 1) x) = d (e p x)) ∧
    (∀ (M N P : ChainComplex A ℤ) (p q : ℤ) (f f' : ∀ n : ℤ, N.X n ⟶ P.X (n + p))
      (g g' : ∀ n : ℤ, M.X n ⟶ N.X (n + q)) (n : ℤ),
      comp (f + f') g n = comp f g n + comp f' g n ∧
      comp f (g + g') n = comp f g n + comp f g' n) ∧
    (∀ (M N P : ChainComplex A ℤ) (p q : ℤ) (f : Map N P p) (g : Map M N q) (i j : ℤ)
      (h : i + (p + q - 1) = j),
      entry (d (comp f g)) i j h =
        entry (comp (d f) g) i j (by lia) +
          p.negOnePow • entry (comp f (d g)) i j (by lia)) ∧
    (∀ (K M N P : ChainComplex A ℤ) (p q r : ℤ) (f : Map K M p) (g : Map M N q) (h : Map N P r)
      (i j : ℤ) (hij : i + (r + q + p) = j),
      entry (comp (comp h g) f) i j hij = entry (comp h (comp g f)) i j (by lia)) ∧
    (∀ (M N : ChainComplex A ℤ) (p : ℤ) (f : Map M N p) (i j : ℤ) (h : i + p = j),
      entry (comp f (one M)) i j (by lia) = entry f i j h ∧
      entry (comp (one N) f) i j (by lia) = entry f i j h) ∧
    (∀ (M N : ChainComplex A ℤ) (p : ℤ),
      Function.Bijective (fun f : Map M N p => toCochain f) ∧
      ∀ f : Map M N p, HomComplex.δ (-p) (-(p - 1)) (toCochain f) = toCochain (d f)) ∧
    ∀ (M N P : ChainComplex A ℤ) (p q : ℤ) (f : Map N P p) (g : Map M N q),
      toCochain (comp f g) = (toCochain g).comp (toCochain f) (by lia)

end HASpec
