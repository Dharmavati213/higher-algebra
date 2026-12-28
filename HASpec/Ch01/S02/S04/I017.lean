module

public import HigherToposTheory.Chapter4.Cofinality
public import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
public import Mathlib.CategoryTheory.Comma.Over.Basic

open CategoryTheory HigherToposTheory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse sectionSpaceRestriction)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.2.4.17 (p. 75). Let `Δ≤n` be the full subcategory of the simplex
category on the objects `[m]` with `m ≤ n`. Let `I` be the full subcategory of the slice of `Δ≤n`
over `[n]` on the injective maps `[m] → [n]`. The functor that forgets the map to `[n]` induces a
right cofinal map from the nerve of `I` to the nerve of `Δ≤n`. Here `n = 0` is allowed.

The conventions of the source (p. 13) call a map `S ⟶ T` left cofinal if it is cofinal in the sense
of Higher Topos Theory, Definition 4.1.1.1, and right cofinal if the opposite map is left cofinal.
The first clause says this, with the predicate `IsCofinal` of that definition. The second clause is
the reformulation given in the same place. Restriction along the map is a homotopy equivalence from
the sections of every left fibration over `T` to its sections over `S`. The shared library uses
the opposite names. Its predicate `IsLeftCofinal` is the second clause.

`AsSmall` moves a category to the universe `u` and does not change its objects and maps. The left
fibrations of the second clause live in the same universe. -/
@[expose] public def HASpec.injectiveSimplicesCofinal : Prop :=
  ∀ n : ℕ,
    let top : SimplexCategory.Truncated n := ⟨⦋n⦌, le_rfl⟩
    let Injective : ObjectProperty (Over top) := fun f ↦
      Function.Injective f.hom.hom.toOrderHom
    let p : AsSmall.{u} Injective.FullSubcategory ⥤ AsSmall.{u} (SimplexCategory.Truncated n) :=
      AsSmall.down ⋙ Injective.ι ⋙ Over.forget top ⋙ AsSmall.up
    IsCofinal (SSet.opFunctor.map (nerveMap p)) ∧
    ∀ (X : SSet.{u}) (q : X ⟶ nerve (AsSmall.{u} (SimplexCategory.Truncated n))),
      IsLeftFibration q →
        HasSimplicialHomotopyInverse (sectionSpaceRestriction (nerveMap p) q (𝟙 _))
