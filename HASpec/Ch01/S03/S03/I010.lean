module

public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.NCategories
public import HigherToposTheory.Chapter5.RightExact

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.3.3.10 (p. 102). It compares finite colimits with finite coproducts and
geometric realizations.

A geometric realization is a colimit of a simplicial object, which is a diagram on `Δop`, the nerve
of the opposite of the simplex category. `AsSmall` moves this category to the universe `u` and does
not change its objects and maps. A finite coproduct is a colimit of a diagram on the nerve of a
finite discrete category. The empty one is included, and its colimit is an initial object. A finite
colimit is a colimit of a diagram on any finite simplicial set. `Admits K C` says that every diagram
`K ⟶ C` has a colimit cone. `Preserves K F` says that `F` takes colimit cones over `K` to colimit
cones.

An `n`-category is the one of Higher Topos Theory, Definition 2.3.4.1. This is an ∞-category in
which homotopic `n`-simplices relative to the boundary are equal, and simplices of dimension greater
than `n` are determined by their boundary. The ordinary categories are the case `n = 1`, up to
isomorphism. The integer `n` is arbitrary. For `n = -2` the source calls a point an `n`-category,
and the library uses this for all `n ≤ -2`. The notion is strict, so it is not invariant under
equivalence. Right exact is the notion of Higher Topos Theory, Definition 5.3.2.1. By Proposition
5.3.2.9 there, it means for a source with finite colimits that the functor preserves finite
colimits.

The clauses are:
1. If an ∞-category `C` has finite coproducts and geometric realizations, then it has all finite
   colimits.
2. If `C` is an `n`-category with finite colimits, then it has geometric realizations.
3. Let `C` and `D` have finite coproducts and geometric realizations. If `F` preserves both, then it
   is right exact.
4. If moreover `C` and `D` are `n`-categories, then every right exact `F` preserves both. If they
   are given with different `n`, then one can take the larger one. -/
@[expose] public def HASpec.rightExactGeometricRealization : Prop :=
  let Δop : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)
  let Admits (K C : SSet.{u}) : Prop := ∀ p : K ⟶ C,
    ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, simplicialJoinInl K Δ[0] ≫ c = p ∧
      IsColimitDiagram c
  let Preserves (K : SSet.{u}) {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ F)
  let AdmitsCoproducts (C : SSet.{u}) : Prop :=
    ∀ (J : Type u) [Finite J], Admits (nerve (Discrete J)) C
  let PreservesCoproducts {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    ∀ (J : Type u) [Finite J], Preserves (nerve (Discrete J)) F
  (∀ (C : SSet.{u}) [C.Quasicategory], AdmitsCoproducts C → Admits Δop C →
    ∀ (K : SSet.{u}) [K.Finite], Admits K C) ∧
  (∀ (n : ℤ) (C : SSet.{u}), IsNCategory n C → (∀ (K : SSet.{u}) [K.Finite], Admits K C) →
    Admits Δop C) ∧
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D),
    AdmitsCoproducts C → Admits Δop C → AdmitsCoproducts D → Admits Δop D →
      (PreservesCoproducts F → Preserves Δop F → IsRightExact F) ∧
      ∀ n : ℤ, IsNCategory n C → IsNCategory n D → IsRightExact F →
        PreservesCoproducts F ∧ Preserves Δop F
