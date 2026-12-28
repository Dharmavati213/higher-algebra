module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe w v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.5.14. Let `A` be a Grothendieck abelian category and let `f`
from `M` to `M'` be a quasi-isomorphism of chain complexes with values in `A`.
* For every fibrant complex `Q`, the map `f` induces a quasi-isomorphism from the mapping complex
  of `M'` and `Q` to the mapping complex of `M` and `Q`.
* If `M` and `M'` are fibrant, then `f` is a chain homotopy equivalence: there is a chain map from
  `M'` to `M` such that both composites with `f` are chain homotopic to the identity.

The source adds in parentheses that `f` then gives an equivalence in the derived ∞-category of
Definition 1.3.5.8. This remark is not part of the statement, because that ∞-category is not yet
available here.

Chain complexes are indexed by all integers and their differentials lower the degree by one.

Fibrant refers to the model structure of Proposition 1.3.5.3, of which only the description of the
three classes of maps is used. A trivial cofibration is a quasi-isomorphism that is a monomorphism
in each degree. The complex `Q` is fibrant if `Q ⟶ 0` has the right lifting property for all
trivial cofibrations.

The predicate `IsMap M N C e` says that `C` is the mapping complex of `M` and `N` from Definition
1.3.2.1. Here `C` is a chain complex of abelian groups and `e p` identifies `C.X p` with the
product over `n` of the groups `M.X n ⟶ N.X (n + p)`. The condition is the printed formula for the
differential. The maps `XIsoOfEq` identify `N.X a` with `N.X b` for `a = b`. Such a pair `C`, `e`
exists for all `M` and `N`, and it is unique up to isomorphism.

The induced map `θ` is composition with `f` in each component. This formula determines `θ`. The
statement includes that it is a chain map. -/
def quasiIsoMapping : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A],
    let trivialCofibrations : MorphismProperty (ChainComplex A ℤ) :=
      fun _ _ i => (∀ k : ℤ, Mono (i.f k)) ∧ QuasiIso i
    let fibrant (Q : ChainComplex A ℤ) : Prop := trivialCofibrations.rlp (0 : Q ⟶ 0)
    let IsMap (M N : ChainComplex A ℤ) (C : ChainComplex AddCommGrpCat.{v} ℤ)
        (e : ∀ p : ℤ, C.X p ≃+ (∀ n : ℤ, M.X n ⟶ N.X (n + p))) : Prop :=
      ∀ (p : ℤ) (x : C.X p) (n : ℤ),
        e (p - 1) (C.d p (p - 1) x) n =
          e p x n ≫ N.d (n + p) (n + (p - 1)) -
            p.negOnePow • M.d n (n - 1) ≫ e p x (n - 1) ≫ (N.XIsoOfEq (by lia)).hom
    ∀ (M M' : ChainComplex A ℤ) (f : M ⟶ M'), QuasiIso f →
      (∀ Q : ChainComplex A ℤ, fibrant Q →
        ∀ (C C' : ChainComplex AddCommGrpCat.{v} ℤ)
          (e : ∀ p : ℤ, C.X p ≃+ (∀ n : ℤ, M'.X n ⟶ Q.X (n + p)))
          (e' : ∀ p : ℤ, C'.X p ≃+ (∀ n : ℤ, M.X n ⟶ Q.X (n + p))),
          IsMap M' Q C e → IsMap M Q C' e' →
            ∃ θ : C ⟶ C',
              (∀ (p : ℤ) (x : C.X p) (n : ℤ), e' p (θ.f p x) n = f.f n ≫ e p x n) ∧
                QuasiIso θ) ∧
      (fibrant M → fibrant M' → ∃ h : HomotopyEquiv M M', h.hom = f)

end HASpec
