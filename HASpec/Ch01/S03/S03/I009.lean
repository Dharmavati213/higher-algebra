module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

/-- Higher Algebra, Lemma 1.3.3.9 (p. 102). Let `A` be an abelian category with enough projective
objects, and let `B` be any category with finite colimits. Restriction to the full subcategory of
projective objects of `A` is an equivalence from the category of right exact functors `A ⥤ B` to
the category of functors from the projective objects to `B` that preserve finite coproducts.

Right exact means that the functor preserves finite colimits. Both sides are full subcategories of
functor categories, so all natural transformations are maps. The initial object is a finite
coproduct, so the functors on the right preserve it. The first clause says that the restriction of
a right exact functor preserves finite coproducts. The second clause is about the functor `θ` that
this gives. It sends `F` to the composite of the inclusion with `F`, and a transformation to its
restriction. `B` need not be additive, and its universes are arbitrary. -/
@[expose] public def HASpec.rightExactProjectiveRestriction : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [EnoughProjectives A]
    (B : Type u') [Category.{v'} B] [HasFiniteColimits B],
    let RightExact : ObjectProperty (A ⥤ B) := fun F ↦ PreservesFiniteColimits F
    let Additive : ObjectProperty ((isProjective A).FullSubcategory ⥤ B) := fun f ↦
      PreservesFiniteCoproducts f
    ∃ h : ∀ F : RightExact.FullSubcategory, Additive ((isProjective A).ι ⋙ F.obj),
      let θ : RightExact.FullSubcategory ⥤ Additive.FullSubcategory :=
        Additive.lift (RightExact.ι ⋙ (Functor.whiskeringLeft _ _ B).obj (isProjective A).ι) h
      θ.IsEquivalence
