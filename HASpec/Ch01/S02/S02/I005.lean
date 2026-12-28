module

public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.EquivalenceCore
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories
  (IsPointed IsZero IsColimitCocone toKanHomotopyCategory)
open SSet (functionSpaceVertexEquiv equivalenceCore)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.2.2.5 (p. 48). Let `C` be a quasicategory.

`Pairs`, `square`, `Complex`, `Gap` and `along` are the notions of 1.2.2.2, written out again.
`HasPushouts C` says that every diagram of the shape `Λ[2, 0]` in `C` has a colimit. `Stable C`
lists the conditions of 1.1.1.9. `Ord n` is the linearly ordered set `0 < 1 < ... < n`, and `lift a`
is the map of these sets given by a morphism `a` of the simplex category. `Core n` is the
equivalence core of `Gap (Ord n) C`, that is, the simplicial subset of all simplices whose edges are
equivalences. `incl n` is its inclusion in the functor quasicategory.

1. A stable quasicategory is pointed and has pushouts. This is the example in the source.
2. Let `C` be pointed with pushouts. Then every `Core n` is a Kan complex, and there is a simplicial
object `G` with value `Core n` at `[n]`. Its structure map for `a : [m] ⟶ [n]` is the restriction of
`Ord n`-complexes along `a`. Since `incl m` is a monomorphism, this condition determines `G` up to a
unique isomorphism compatible with the maps `e n`. All values of `G` are Kan complexes.
3. The Waldhausen K-theory of `C` is defined in the source as a geometric realization of the
bisimplicial set `G`. Here `K` is the diagonal of `G`, which is the example given in the source. The
last clause says that `K` is a geometric realization in the homotopy invariant sense. The canonical
map `gamma G` from the homotopy colimit of `G` to `K` is an isomorphism in the homotopy category of
Kan complexes. So any other model of the realization gives the same homotopy type.

The source also says that this recovers the usual K-theory of an `A∞`-ring `A`, when `C` is the
smallest stable subcategory of the `A`-modules which contains `A`. This is not stated here. The
library has no `A∞`-rings, no quasicategory of modules over them and no second definition of their
K-theory to compare with. A comparison also has to fix a convention. In the usual convention the
K-theory space is the loop space of the realization `K`, not `K` itself. -/
@[expose] public def HASpec.gapSimplicialObject : Prop :=
  let Pairs (I : Type u) [LinearOrder I] : Type u := {p : I × I // p.1 ≤ p.2}
  let corners {I : Type u} [LinearOrder I] {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
      SquarePoset.{u} →o Pairs I :=
    { toFun p := ⟨(if p.down.2 = 0 then i else j, if p.down.1 = 0 then j else k), by
        dsimp only; split_ifs <;> order⟩
      monotone' := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
        dsimp only at ha hb
        refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs <;> first | order | (exfalso; omega) }
  let square {I : Type u} [LinearOrder I] {C : SSet.{u}} (F : nerve (Pairs I) ⟶ C) {i j k : I}
      (hij : i ≤ j) (hjk : j ≤ k) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    squareIsoNerve.hom ≫ nerveMap (corners hij hjk).monotone.functor ≫ F
  let Complex {I : Type u} [LinearOrder I] {C : SSet.{u}} (F : nerve (Pairs I) ⟶ C) : Prop :=
    (∀ i : I, IsZero C (F.app _ (nerveEquiv.symm ⟨(i, i), le_rfl⟩))) ∧
      ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k), IsPushoutSquare (square F hij hjk)
  let Gap (I : Type u) [LinearOrder I] (C : SSet.{u}) :
      ((ihom (nerve (Pairs I))).obj C).Subcomplex :=
    fullSubcategory _ fun X ↦
      Complex ((functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv X))
  let along {I J : Type u} [LinearOrder I] [LinearOrder J] (f : J →o I) :
      nerve (Pairs J) ⟶ nerve (Pairs I) :=
    nerveMap (Monotone.functor
      (f := fun p : Pairs J ↦ (⟨(f p.1.1, f p.1.2), f.monotone p.2⟩ : Pairs I))
      fun _ _ h ↦ ⟨f.monotone h.1, f.monotone h.2⟩)
  let Stable (C : SSet.{u}) : Prop :=
    let corner (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : C _⦋0⦌ :=
      σ.app (op ⦋0⦌) (squareShapeVertex 0 1)
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C,
      (∃ σ, IsZero C (corner σ) ∧ IsPullbackSquare σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, IsZero C (corner σ) ∧ IsPushoutSquare σ ∧ squareTopEdge σ = f) ∧
    ∀ σ, IsZero C (corner σ) → (IsPullbackSquare σ ↔ IsPushoutSquare σ)
  let HasPushouts (C : SSet.{u}) : Prop :=
    ∀ p : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsColimitCocone p c
  let Ord (n : ℕ) : Type u := ULift.{u} (Fin (n + 1))
  let lift {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) : Ord m →o Ord n :=
    ⟨fun i ↦ ⟨a.toOrderHom i.down⟩, fun _ _ h ↦ a.toOrderHom.monotone h⟩
  ∀ (C : SSet.{u}) [C.Quasicategory],
    (Stable C → IsPointed C ∧ HasPushouts C) ∧
    (IsPointed C → HasPushouts C →
      let Core (n : ℕ) : SSet.{u} := equivalenceCore (Gap (Ord n) C : SSet.{u})
      let incl (n : ℕ) : Core n ⟶ (ihom (nerve (Pairs (Ord n)))).obj C :=
        (equivalenceCore (Gap (Ord n) C : SSet.{u})).ι ≫ (Gap (Ord n) C).ι
      (∀ n, (Core n).KanComplex) ∧
      ∃ (G : SimplicialObject SSet.{u}) (e : ∀ n : ℕ, G.obj (op ⦋n⦌) ≅ Core n),
        (∀ (m n : ℕ) (a : ⦋m⦌ ⟶ ⦋n⦌), G.map a.op ≫ (e m).hom ≫ incl m =
          (e n).hom ≫ incl n ≫ (MonoidalClosed.pre (along (lift a))).app C) ∧
        (∀ n, (G.obj n).KanComplex) ∧
        let K : SSet.{u} := BisimplicialDiagonal.diagonal.obj G
        IsIso (show BisimplicialDiagonal.homotopyColimit G ⟶ toKanHomotopyCategory.obj K from
          BisimplicialDiagonal.gamma G))
