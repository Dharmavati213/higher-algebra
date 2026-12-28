module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.FiberSquares
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories
  (IsPointed IsZero IsStableQuasicategory squareCoconeEquiv IsCofiberSquare)
open SSet (functionSpaceVertexEquiv)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.2.2.2 (p. 47). Let `C` be a pointed quasicategory and `I` a
linearly ordered set. `Pairs I` is the partially ordered set of pairs `i ≤ j` in `I`, with the order
of both entries. An `I`-complex in `C` is a map `F` from the nerve of `Pairs I` to `C` with the two
printed properties, which are written out in the local predicate `Complex`.
(1) Every `F (i, i)` is a zero object.
(2) For all `i ≤ j ≤ k` the square with `F (i, j) ⟶ F (i, k)` on top and `F (j, j) ⟶ F (j, k)` at
the bottom is a pushout square.
`square F hij hjk` is this square. It has `F (i, j)` at the vertex 00, `F (i, k)` at 10, `F (j, j)`
at 01 and `F (j, k)` at 11. So the zero object is at the lower left, as in 1.1.1.4. `Gap I C` is the
full subcategory of the functor quasicategory on the `I`-complexes.

The clauses are additions. They compare this with other descriptions.
1. The order on `Pairs I` is the printed one.
2. `F` is a complex if and only if all these squares are cofiber squares in the sense of the shared
library, that is, colimit cocones on spans with a zero object at one end.
3. In (2) it is enough to take `i < j < k`. The other squares have two opposite identity edges, so
they are pushouts for every `F`.
4. If `C` is stable, then pushout squares can be replaced by pullback squares.
5. A functor which is equivalent to a complex is a complex. So `Gap I C` is closed under
equivalence in the functor quasicategory.
6. A map lands in `Gap I C` if and only if its values on vertices are complexes. This is what it
means to be a full subcategory. `Gap I C` is a quasicategory.
7. Restriction along an order-preserving map `J → I` takes `I`-complexes to `J`-complexes. -/
@[expose] public def HASpec.gapComplexes : Prop :=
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
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C → ∀ (I : Type u) [LinearOrder I],
    (∀ p q : Pairs I, p ≤ q ↔ p.1.1 ≤ q.1.1 ∧ p.1.2 ≤ q.1.2) ∧
    (∀ F : nerve (Pairs I) ⟶ C, Complex F ↔
      ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k), IsCofiberSquare
        (squareCoconeEquiv C (horn22LeftConeIsoSquare.hom ≫ square F hij hjk)).1
        (squareCoconeEquiv C (horn22LeftConeIsoSquare.hom ≫ square F hij hjk)).2) ∧
    (∀ F : nerve (Pairs I) ⟶ C, Complex F ↔
      (∀ i : I, IsZero C (F.app _ (nerveEquiv.symm ⟨(i, i), le_rfl⟩))) ∧
        ∀ (i j k : I) (hij : i < j) (hjk : j < k), IsPushoutSquare (square F hij.le hjk.le)) ∧
    (IsStableQuasicategory C → ∀ F : nerve (Pairs I) ⟶ C, Complex F ↔
      (∀ i : I, IsZero C (F.app _ (nerveEquiv.symm ⟨(i, i), le_rfl⟩))) ∧
        ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k), IsPullbackSquare (square F hij hjk)) ∧
    (∀ F F' : nerve (Pairs I) ⟶ C, AreHomotopic F F' → Complex F → Complex F') ∧
    (∀ (K : SSet.{u}) (H : K ⟶ (ihom (nerve (Pairs I))).obj C), SSet.Subcomplex.range H ≤ Gap I C ↔
      ∀ x : K _⦋0⦌, Complex ((functionSpaceVertexEquiv _ C).symm (H.app _ x))) ∧
    (Gap I C : SSet.{u}).Quasicategory ∧
    ∀ (J : Type u) [LinearOrder J] (f : J →o I) (F : nerve (Pairs I) ⟶ C),
      Complex F → Complex (along f ≫ F)
