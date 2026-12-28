module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HASpec

/-- Higher Algebra, Lemma 1.3.2.20. Let `A` be an abelian category. Let `P` be a chain complex of
projective objects of `A` such that `P.X n` is zero for all sufficiently negative `n`. Then every
quasi-isomorphism `g` from `Q` to `Q'` induces a quasi-isomorphism from the mapping complex of `P`
and `Q` to the mapping complex of `P` and `Q'`.

Chain complexes are indexed by all integers and their differentials lower the degree by one. The
predicate `IsMap M N C e` says that `C` is the mapping complex of `M` and `N` from Definition
1.3.2.1. Here `C` is a chain complex of abelian groups and `e p` identifies `C.X p` with the
product over `n` of the groups `M.X n ⟶ N.X (n + p)`. The condition is the printed formula for the
differential. The maps `XIsoOfEq` identify `N.X a` with `N.X b` for `a = b`. Such a pair `C`, `e`
exists for all `M` and `N`, and it is unique up to isomorphism.

The induced map `θ` is composition with `g` in each component. This formula determines `θ`. The
statement includes that it is a chain map. -/
def projectiveMapping : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    let IsMap (M N : ChainComplex A ℤ) (C : ChainComplex AddCommGrpCat.{v} ℤ)
        (e : ∀ p : ℤ, C.X p ≃+ (∀ n : ℤ, M.X n ⟶ N.X (n + p))) : Prop :=
      ∀ (p : ℤ) (x : C.X p) (n : ℤ),
        e (p - 1) (C.d p (p - 1) x) n =
          e p x n ≫ N.d (n + p) (n + (p - 1)) -
            p.negOnePow • M.d n (n - 1) ≫ e p x (n - 1) ≫ (N.XIsoOfEq (by lia)).hom
    ∀ (P Q Q' : ChainComplex A ℤ) (g : Q ⟶ Q'),
      (∀ n : ℤ, Projective (P.X n)) → (∃ a : ℤ, ∀ n < a, IsZero (P.X n)) → QuasiIso g →
        ∀ (C C' : ChainComplex AddCommGrpCat.{v} ℤ)
          (e : ∀ p : ℤ, C.X p ≃+ (∀ n : ℤ, P.X n ⟶ Q.X (n + p)))
          (e' : ∀ p : ℤ, C'.X p ≃+ (∀ n : ℤ, P.X n ⟶ Q'.X (n + p))),
          IsMap P Q C e → IsMap P Q' C' e' →
            ∃ θ : C ⟶ C',
              (∀ (p : ℤ) (x : C.X p) (n : ℤ), e' p (θ.f p x) n = e p x n ≫ g.f (n + p)) ∧
                QuasiIso θ

end HASpec
