module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace HASpec

/-- Higher Algebra, Definition 1.3.5.1. Let `A` be an abelian category. The printed definition
asks that `A` be presentable and that monomorphisms be closed under small filtered colimits.
Both conditions together hold exactly when `A` is a Grothendieck abelian category in the sense of
Mathlib, which asks for locally small hom sets, exact small filtered colimits and a separator.

*Small* refers to a universe `w`. The objects and morphisms of `A` may lie in other universes.
The item does not repeat the meaning of *presentable*. It is written out from Higher Topos Theory,
Definition A.1.1.2: hom sets are small, small colimits exist, every object is a colimit of a small
diagram with values in one fixed small set `S` of objects, and every object is `κ`-compact for
some small regular cardinal `κ`. Mathlib says `κ`-presentable for `κ`-compact.

Closure of monomorphisms under filtered colimits is read in the category of arrows: a natural
transformation between small filtered diagrams that is a monomorphism at each index induces a
monomorphism between the colimits.

Two further clauses compare the two conditions one at a time. Presentability is Mathlib's
`IsLocallyPresentable`. If small filtered colimits exist, the closure condition is the axiom AB5,
that is, exactness of small filtered colimits. -/
def grothendieckAbelian : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    let presentable : Prop :=
      LocallySmall.{w} A ∧ HasColimitsOfSize.{w, w} A ∧
      (∃ S : Set A, Small.{w} S ∧ ∀ X : A,
        ∃ (J : Type w) (_ : SmallCategory J) (F : J ⥤ A) (c : Cocone F),
          (∀ j, F.obj j ∈ S) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X)) ∧
      ∀ X : A, ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), IsCardinalPresentable X κ
    let monomorphismsClosed : Prop :=
      ∀ (J : Type w) [SmallCategory J] [IsFiltered J] (F G : J ⥤ A) (α : F ⟶ G)
        (c : Cocone F) (d : Cocone G) (hc : IsColimit c) (_ : IsColimit d),
        (∀ j, Mono (α.app j)) → Mono (hc.map d α)
    (presentable ∧ monomorphismsClosed ↔ IsGrothendieckAbelian.{w} A) ∧
      (presentable ↔ IsLocallyPresentable.{w} A) ∧
      ∀ [HasFilteredColimitsOfSize.{w, w} A], monomorphismsClosed ↔ AB5OfSize.{w, w} A

end HASpec
