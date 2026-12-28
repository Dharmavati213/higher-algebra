module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe w v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.5.17. Let `A` be a Grothendieck abelian category, let `M` be a
fibrant chain complex with values in `A` and let `n` be an integer such that the homology of `M`
vanishes in all degrees `k > n`. Then there is a fibrant complex `M'` that is zero in all degrees
`k > n` and equivalent to `M`. More precisely, there are chain maps `t` from `M` to `τ` and `s`
from `τ` to `M'` with the following properties.
* The map `t` exhibits `τ` as the truncation of `M` displayed in the source. The complex `τ` is
  zero in degrees `k > n`, the map `t` is an isomorphism in degrees `k < n`, and `t.f n` is a
  cokernel of the differential from `M.X (n + 1)` to `M.X n`.
* Both `t` and `s` are quasi-isomorphisms.
* Every `M'.X k` is injective, `M'.X k` is zero for `k > n`, and `M'` is fibrant.
* The composite of `t` and `s` is a chain homotopy equivalence.

Chain complexes are indexed by all integers and their differentials lower the degree by one.

By Definition 1.3.5.8 the objects of the derived ∞-category are the fibrant complexes, and it is a
full subcategory of the differential graded nerve. So an equivalence between two of its objects is
a chain homotopy equivalence, and this is how the equivalence is stated here. The complex `M'`
lies in the same subcategory as `M` in Definition 1.3.5.16, because it is zero in degrees `k > n`.

Fibrant refers to the model structure of Proposition 1.3.5.3, of which only the description of the
three classes of maps is used. A trivial cofibration is a quasi-isomorphism that is a monomorphism
in each degree. A complex `K` is fibrant if `K ⟶ 0` has the right lifting property for all
trivial cofibrations.

The source also says that the truncation may fail to be fibrant. This is only a motivation for the
choice of `M'` and is not part of the statement. Under the assumptions made here `τ` is in fact
always fibrant. -/
def truncatedFibrantModel : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A],
    let trivialCofibrations : MorphismProperty (ChainComplex A ℤ) :=
      fun _ _ i => (∀ k : ℤ, Mono (i.f k)) ∧ QuasiIso i
    let fibrant (K : ChainComplex A ℤ) : Prop := trivialCofibrations.rlp (0 : K ⟶ 0)
    ∀ (M : ChainComplex A ℤ) (n : ℤ), fibrant M → (∀ k > n, IsZero (M.homology k)) →
      ∃ (τ M' : ChainComplex A ℤ) (t : M ⟶ τ) (s : τ ⟶ M'),
        ((∀ k > n, IsZero (τ.X k)) ∧ (∀ k < n, IsIso (t.f k)) ∧
          ∃ w : M.d (n + 1) n ≫ t.f n = 0, Nonempty (IsColimit (CokernelCofork.ofπ (t.f n) w))) ∧
        QuasiIso t ∧ QuasiIso s ∧
        (∀ k : ℤ, Injective (M'.X k)) ∧ (∀ k > n, IsZero (M'.X k)) ∧ fibrant M' ∧
        ∃ h : HomotopyEquiv M M', h.hom = t ≫ s

end HASpec
