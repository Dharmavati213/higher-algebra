module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsZero IsColimitCocone)
open SSet (functionSpaceVertexEquiv)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.2.2.4 (p. 48). Let `C` be a pointed quasicategory in which every diagram
of the shape `Λ[2, 0]` has a colimit, that is, `C` admits pushouts. Let `I` be a linearly ordered
set with a least element `⊥`, and let `I₀` be the set of all other elements. Then the restriction
of `I`-complexes along the map `i ↦ (⊥, i)` from `I₀` to the pairs `i ≤ j` is an equivalence of
quasicategories from `Gap I C` to the functor quasicategory on `I₀`.

`Pairs`, `square`, `Complex` and `Gap` are the notions of 1.2.2.2, written out again. `embed` is the
map `i ↦ (⊥, i)` and `restrict` is the restriction along its nerve. The first clause says that
`embed` identifies `I₀` with a subset of `Pairs I` which has the induced order. The second clause is
the printed statement. The third clause is stronger. It says that `restrict` is a trivial Kan
fibration, so every functor on `I₀` is strictly the restriction of a complex, and such a complex is
unique up to a contractible choice.

Two points of reading. The union `I₀ ∪ {-∞}` in the source is read as a disjoint union. If `⊥` were
in `I₀`, then the restriction of a complex would have a zero object at `⊥`, and the statement would
be false for most `C`. The set `I₀` may be empty. Then `Gap I C` is the quasicategory of zero
objects of `C`, and the statement says that it is equivalent to a point. -/
@[expose] public def HASpec.gapRestriction : Prop :=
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
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    (∀ p : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsColimitCocone p c) →
    ∀ (I : Type u) [LinearOrder I] [OrderBot I],
      let I₀ : Type u := {i : I // i ≠ ⊥}
      let embed (i : I₀) : Pairs I := ⟨(⊥, i.1), bot_le⟩
      let embed_mono : Monotone embed := fun _ _ h ↦ ⟨le_rfl, h⟩
      let restrict : (Gap I C : SSet.{u}) ⟶ (ihom (nerve I₀)).obj C :=
        (Gap I C).ι ≫ (MonoidalClosed.pre (nerveMap embed_mono.functor)).app C
      (∀ i j : I₀, embed i ≤ embed j ↔ i ≤ j) ∧
      SSet.categoricalEquivalences restrict ∧
      trivialKanFibrations restrict
