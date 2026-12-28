module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology SSet.modelCategoryQuillen
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Lemma 1.3.2.21. Let `A` be an abelian category and let `P` and `Q` be chain
complexes with values in `A`. Suppose that every `P.X n` is projective, that `P.X n` is zero for
`n < 0`, and that the homology of `Q` vanishes in positive degrees.
* There is an isomorphism `φ` of abelian groups from `Ext⁰(P, Q)` to the group of maps from
  `H₀(P)` to `H₀(Q)`. It sends the class of a chain map `f` to the map `H₀(f)`. This formula
  determines `φ`. Here `Ext⁰(P, Q)` is the group of chain homotopy classes of chain maps, which is
  a group of morphisms in Mathlib's `HomotopyCategory`.
* The homology of the mapping complex of `P` and `Q` vanishes in positive degrees.
* The mapping space of `P` and `Q` is discrete. It has a map `q` to a constant simplicial set
  that is a trivial Kan fibration. So the fibres of `q` are the connected components of the
  mapping space, and all of them are contractible. The constant simplicial set is the group of maps
  from `H₀(P)` to `H₀(Q)`. The map `q` is a map of simplicial abelian groups and sends the vertex
  given by a chain map `f` to `H₀(f)`. So the first isomorphism is also the one on components.

Chain complexes are indexed by all integers and their differentials lower the degree by one.

The mapping space is the simplicial set of Construction 1.3.1.13, built in three steps.
* `IsMap M N C e` says that `C` is the mapping complex of `M` and `N` from Definition 1.3.2.1.
  Here `C` is a chain complex of abelian groups and `e p` identifies `C.X p` with the product over
  `n` of the groups `M.X n ⟶ N.X (n + p)`. The condition is the printed formula for the
  differential. The maps `XIsoOfEq` identify `N.X a` with `N.X b` for `a = b`.
* `IsTrunc C T i` says that `T` is the truncation of `C` to nonnegative degrees, with inclusion
  `i`. The inclusion commutes with the differentials. It is bijective in positive degrees. In
  degree zero it is injective and its image is the kernel of the differential of `C`. Complexes that
  vanish in negative degrees are replaced by `ChainComplex _ ℕ`.
* The mapping space is the underlying simplicial set `U.obj (DK.obj T)`. Here `DK` is the
  Dold–Kan functor, which is Mathlib's `AlgebraicTopology.DoldKan.Γ₀`. Its vertices are the
  elements `x` of `T.X 0`, by the map `(DoldKan.Γ₀.splitting T).ι 0`.

Pairs `C`, `e` and `T`, `i` with these properties exist, and they are unique up to a unique
isomorphism compatible with `e` or `i`. The statement holds for every choice of them.

The source speaks of the mapping space of the differential graded nerve. Remark 1.3.1.12
identifies that space with the one used here. This identification is a separate item and is not
part of the statement.

The class `I` consists of the boundary inclusions `∂Δ[n] ⟶ Δ[n]` for `n ≥ 0`, and a trivial Kan
fibration is a map with the right lifting property for `I`. -/
def discreteMappingSpace : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    let IsMap (M N : ChainComplex A ℤ) (C : ChainComplex AddCommGrpCat.{v} ℤ)
        (e : ∀ p : ℤ, C.X p ≃+ (∀ n : ℤ, M.X n ⟶ N.X (n + p))) : Prop :=
      ∀ (p : ℤ) (x : C.X p) (n : ℤ),
        e (p - 1) (C.d p (p - 1) x) n =
          e p x n ≫ N.d (n + p) (n + (p - 1)) -
            p.negOnePow • M.d n (n - 1) ≫ e p x (n - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let IsTrunc (C : ChainComplex AddCommGrpCat.{v} ℤ) (T : ChainComplex AddCommGrpCat.{v} ℕ)
        (i : ∀ n : ℕ, T.X n ⟶ C.X n) : Prop :=
      (∀ (n : ℕ) (x : T.X (n + 1)), i n (T.d (n + 1) n x) = C.d (n + 1 : ℕ) n (i (n + 1) x)) ∧
      (∀ n : ℕ, 0 < n → Function.Bijective (i n)) ∧
      Function.Injective (i 0) ∧
      ∀ y : C.X (0 : ℕ), (∃ x, i 0 x = y) ↔ C.d (0 : ℕ) (-1) y = 0
    let DK : ChainComplex AddCommGrpCat.{v} ℕ ⥤ SimplicialObject AddCommGrpCat.{v} := DoldKan.Γ₀
    let U : SimplicialObject AddCommGrpCat.{v} ⥤ SSet.{v} :=
      (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})
    let homotopyClasses := HomotopyCategory.quotient A (ComplexShape.down ℤ)
    ∀ P Q : ChainComplex A ℤ,
      (∀ n : ℤ, Projective (P.X n)) → (∀ n < 0, IsZero (P.X n)) →
      (∀ n > 0, IsZero (Q.homology n)) →
        (∃ φ : (homotopyClasses.obj P ⟶ homotopyClasses.obj Q) ≃+ (P.homology 0 ⟶ Q.homology 0),
          ∀ f : P ⟶ Q, φ (homotopyClasses.map f) = HomologicalComplex.homologyMap f 0) ∧
        ∀ (C : ChainComplex AddCommGrpCat.{v} ℤ)
          (e : ∀ p : ℤ, C.X p ≃+ (∀ n : ℤ, P.X n ⟶ Q.X (n + p)))
          (T : ChainComplex AddCommGrpCat.{v} ℕ) (i : ∀ n : ℕ, T.X n ⟶ C.X n),
          IsMap P Q C e → IsTrunc C T i →
            (∀ p > 0, IsZero (C.homology p)) ∧
            ∃ q : DK.obj T ⟶ (SimplicialObject.const AddCommGrpCat.{v}).obj
                (AddCommGrpCat.of (P.homology 0 ⟶ Q.homology 0)),
              (∀ (x : T.X 0) (f : P ⟶ Q),
                (∀ n : ℤ, e (0 : ℕ) (i 0 x) n = f.f n ≫ (Q.XIsoOfEq (by simp)).hom) →
                  q.app (op ⦋0⦌) ((DoldKan.Γ₀.splitting T).ι 0 x) =
                    HomologicalComplex.homologyMap f 0) ∧
              I.rlp (U.map q)

end HASpec
