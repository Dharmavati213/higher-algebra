module

public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset MonoidalCategory HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.2.17. The mapping cone of a map `f : M ⟶ M'` of chain complexes in
an additive category `A` is a cofiber of `f` in the ∞-category of chain complexes.

Chain complexes are indexed by all integers and their differentials lower the degree by one.
Additivity of `A` is read as a `Preadditive` structure and finite biproducts.
The differential graded nerve is described as in Remark 1.3.2.2.
* `Map M N p` is the product over all integers `k` of the groups `M.X k ⟶ N.X (k + p)`, and `d` is
  the printed differential, `d` after `f` minus `(-1) ^ p` times `f` after `d`. This is Definition
  1.3.2.1. The maps `XIsoOfEq` identify `N.X a` with `N.X b` for `a = b`.
* `comp h g f` is `g` after `f`, with a proof `h` that the degrees add up.
* `IsSub I a b m` says that the subset `I` of `[n]` has least element `a`, greatest element `b` and
  `m` elements between them, with `a < b`.
* `Fam n` consists of the families `x` of complexes `x.1 i` for `i` in `[n]` and of elements
  `x.2 I h` of `Map (x.1 a) (x.1 b) m`, the printed `f_I`.
* `Eqn x` is equation (1.1) of Construction 1.3.1.6. If `i` is the printed `i_j`, then exactly `j`
  elements of `I` are greater than `i`.
* `op α x` is the printed action of a monotone map `α`. The element for `J` is that of the image of
  `J` if `α` is injective on `J`. It is the identity if `J` has two elements with the same image.
  Otherwise it is zero.
* `strict F` is the family of a chain `F` of maps of complexes. Its elements are the composites in
  `F` for sets with two elements and zero for larger sets.
* `IsCone f i j` says that the complex `K` is the mapping cone of `f`. In degree `n` it is the direct
  sum of `M'.X n` and `M.X (n - 1)` with the inclusions `i.f n` and `j n`. The inclusion `i` is a
  chain map. The differential of `K` sends `x` in `M.X (n - 1)` to `f x - d x`.

The complex `E(1) ⊗ M` is the case `f = 𝟙 M`. Indeed `E(1)` has generators `e₁`, `e₀` in degrees `1`
and `0` with `d e₁ = e₀`. So the tensor product is in degree `n` the direct sum of `e₀ ⊗ M.X n` and
`e₁ ⊗ M.X (n - 1)`, and `d (e₁ ⊗ x) = e₀ ⊗ x - e₁ ⊗ d x`. The map `i₀` is `x ↦ e₀ ⊗ x`.

The claims are as follows.
* Every map has a mapping cone. In particular `E(1) ⊗ M` exists.
* For `E = E(1) ⊗ M` and any mapping cone `K` of `f` there is a map `g : E ⟶ K` that is the identity
  on the summands `M.X (n - 1)`. It gives the printed pushout square of chain complexes.
* Let `N`, `e` be a differential graded nerve, that is, `N` is a simplicial set with bijections `e`
  from its simplices to the families with `Eqn`, such that the operators of `N` are given by `op`.
  The pushout square gives a square `σ` in `N`. Its two triangles are the strict simplices of
  `f`, `i` and of `i₀`, `g`, so its top edge is `f` and its right edge is `i`. The vertex 01 of `σ`,
  which is `E`, is a zero object of `N`, and `σ` is a pushout square. So `σ` is a cofiber sequence,
  and `K` is a cofiber of `f`.

`triangle 1 0` and `triangle 0 1` are the `2`-simplices of the square through the vertices
`00`, `10`, `11` and `00`, `01`, `11`. -/
def mappingConeCofiber : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
    let Map (M N : ChainComplex A ℤ) (p : ℤ) : Type v := ∀ k : ℤ, M.X k ⟶ N.X (k + p)
    let d {M N : ChainComplex A ℤ} {p q : ℤ} (h : p = q + 1) (f : Map M N p) : Map M N q :=
      fun k => f k ≫ N.d (k + p) (k + q) -
        p.negOnePow • M.d k (k - 1) ≫ f (k - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let comp {M N P : ChainComplex A ℤ} {p q r : ℤ} (h : p + q = r) (g : Map N P p)
        (f : Map M N q) : Map M P r := fun k => f k ≫ g (k + q) ≫ (P.XIsoOfEq (by lia)).hom
    let IsSub {n : ℕ} (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : Prop :=
      a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) ∧ #I = m + 2
    let Fam (n : ℕ) : Type (max u v) :=
      Σ M : Fin (n + 1) → ChainComplex A ℤ, ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)}
        {m : ℤ}, IsSub I a b m → ∀ k : ℤ, (M a).X k ⟶ (M b).X (k + m)
    let Eqn {n : ℕ} (x : Fam n) : Prop :=
      ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (h : IsSub I a b m) (k : ℤ),
        d (by lia : m = m - 1 + 1) (x.2 I h) k =
          ∑ i : {i // i ∈ I ∧ a < i ∧ i < b}, (-1 : ℤ) ^ #(I.filter (i.1 < ·)) •
            (x.2 (I.erase i) (by grind : IsSub _ a b (m - 1)) k -
              comp (by
                  grind [card_union_add_card_inter,
                    show I.filter (i.1 ≤ ·) ∪ I.filter (· ≤ i.1) = I by grind,
                    show I.filter (i.1 ≤ ·) ∩ I.filter (· ≤ i.1) = {i.1} by grind] :
                  (#(I.filter (i.1 ≤ ·)) - 2 : ℤ) + (#(I.filter (· ≤ i.1)) - 2) = m - 1)
                (x.2 (I.filter (i.1 ≤ ·)) (by grind : IsSub _ i b _))
                (x.2 (I.filter (· ≤ i.1)) (by grind : IsSub _ a i _)) k)
    let op {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam n) : Fam m :=
      ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
        open Classical in
        if hα : Set.InjOn α J then
          x.2 (J.image α) (by
            grind [card_image_of_injOn, Set.InjOn, α.monotone h.2.2.1.le, OrderHom.monotone,
              Monotone] : IsSub _ (α a) (α b) q)
        else if hJ : #J = 2 ∧ α a = α b then fun k =>
          eqToHom (by simp only [hJ.2, show q = 0 by grind, add_zero])
        else 0⟩
    let strict {n : ℕ} (F : ComposableArrows (ChainComplex A ℤ) n) : Fam n :=
      ⟨F.obj, fun I {a b} {m} h k =>
        if hI : #I = 2 then
          (F.map (homOfLE h.2.2.1.le)).f k ≫ ((F.obj b).XIsoOfEq (by grind)).hom
        else 0⟩
    let IsCone {M M' K : ChainComplex A ℤ} (f : M ⟶ M') (i : M' ⟶ K)
        (j : ∀ n : ℤ, M.X (n - 1) ⟶ K.X n) : Prop :=
      ∀ n : ℤ, Nonempty (IsColimit (BinaryCofan.mk (i.f n) (j n))) ∧
        j n ≫ K.d n (n - 1) =
          f.f (n - 1) ≫ i.f (n - 1) - M.d (n - 1) (n - 1 - 1) ≫ j (n - 1)
    let triangle (p q : Fin 2) : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) _⦋2⦌ :=
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ p),
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ q))
    ∀ (M M' : ChainComplex A ℤ) (f : M ⟶ M'),
      (∃ (K : ChainComplex A ℤ) (i : M' ⟶ K) (j : _), IsCone f i j) ∧
      ∀ (E K : ChainComplex A ℤ) (i₀ : M ⟶ E) (j₀ : ∀ n : ℤ, M.X (n - 1) ⟶ E.X n)
        (i : M' ⟶ K) (j : ∀ n : ℤ, M.X (n - 1) ⟶ K.X n),
        IsCone (𝟙 M) i₀ j₀ → IsCone f i j →
          ∃ g : E ⟶ K, (∀ n : ℤ, j₀ n ≫ g.f n = j n) ∧ IsPushout f i₀ i g ∧
            ∀ (N : SSet.{max u v}) (e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam n // Eqn x}),
              (∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
                (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1) →
              ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ N,
                (e 2 (σ.app (.op ⦋2⦌) (triangle 1 0))).1 = strict (ComposableArrows.mk₂ f i) ∧
                (e 2 (σ.app (.op ⦋2⦌) (triangle 0 1))).1 = strict (ComposableArrows.mk₂ i₀ g) ∧
                IsZero N (σ.app (.op ⦋0⦌) (squareShapeVertex 0 1)) ∧
                IsPushoutSquare σ

end HASpec
