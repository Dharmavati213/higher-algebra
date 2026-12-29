module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import HigherToposTheory.Chapter1.OrdinaryPresentability
import HigherToposTheory.Chapter7.GrothendieckAbelianPresentability

/-!
# Grothendieck abelian categories and presentability

An abelian category is a Grothendieck abelian category exactly when it is locally presentable and
monomorphisms are closed under small filtered colimits. The hard part is that a Grothendieck
abelian category is locally presentable. This is taken from the `HigherToposTheory` library.

Two reformulations make this usable. The axiom AB5 only has to be tested on monomorphisms, because
a colimit functor into an abelian category is right exact. Local presentability can be written out
as four conditions: small hom sets, small colimits, a small set of objects that generates all
objects under small colimits, and presentability of each object.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace HigherAlgebra.GrothendieckAbelian

/-- A category is locally presentable exactly when it is locally small, has small colimits, is
generated under small colimits by a small set of objects, and each of its objects is presentable. -/
theorem isLocallyPresentable_iff (A : Type u) [Category.{v} A] :
    IsLocallyPresentable.{w} A ↔
      LocallySmall.{w} A ∧ HasColimitsOfSize.{w, w} A ∧
        (∃ S : Set A, Small.{w} S ∧ ∀ X : A,
          ∃ (J : Type w) (_ : SmallCategory J) (F : J ⥤ A) (c : Cocone F),
            (∀ j, F.obj j ∈ S) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X)) ∧
        ∀ X : A, ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), IsCardinalPresentable X κ := by
  rw [← HigherToposTheory.isOrdinaryPresentable_iff_isLocallyPresentable]
  constructor
  · rintro ⟨h₁, ⟨P, hP, h₂⟩, h₃, h₄⟩
    refine ⟨h₄, h₁, ⟨{X | P X}, hP, fun X => ?_⟩, fun X => ?_⟩
    · obtain ⟨J, _, ⟨p⟩⟩ := h₂ X
      exact ⟨J, inferInstance, p.diag, _, p.prop_diag_obj, ⟨p.isColimit⟩, ⟨Iso.refl _⟩⟩
    · obtain ⟨κ, _, h⟩ := h₃ X
      exact ⟨κ, inferInstance, (HigherToposTheory.isPosetCompact_iff_isCardinalPresentable X κ).1 h⟩
  · rintro ⟨h₁, h₂, ⟨S, hS, h₃⟩, h₄⟩
    refine ⟨h₂, ⟨fun X => X ∈ S, hS, fun X => ?_⟩, fun X => ?_, h₁⟩
    · obtain ⟨J, _, F, c, hF, ⟨hc⟩, ⟨e⟩⟩ := h₃ X
      exact ⟨J, inferInstance, ⟨{
        diag := F
        ι := c.ι ≫ (Functor.const J).map e.hom
        isColimit := hc.ofIsoColimit (Cocone.ext e)
        prop_diag_obj := hF }⟩⟩
    · obtain ⟨κ, _, h⟩ := h₄ X
      exact ⟨κ, inferInstance, (HigherToposTheory.isPosetCompact_iff_isCardinalPresentable X κ).2 h⟩

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- Let `A` be an abelian category with filtered colimits. The axiom AB5 holds exactly when the
colimit of a filtered system of monomorphisms is a monomorphism. -/
theorem ab5OfSize_iff_mono_map [HasFilteredColimitsOfSize.{w, w} A] :
    AB5OfSize.{w, w} A ↔
      ∀ (J : Type w) [SmallCategory J] [IsFiltered J] (F G : J ⥤ A) (α : F ⟶ G)
        (c : Cocone F) (d : Cocone G) (hc : IsColimit c) (_ : IsColimit d),
        (∀ j, Mono (α.app j)) → Mono (hc.map d α) := by
  constructor
  · intro _ J _ _ F G α c d hc hd hα
    exact MorphismProperty.IsStableUnderColimitsOfShape.condition
      (W := MorphismProperty.monomorphisms A) (J := J) _ _ _ _ hc hd α hα (hc.map d α)
      (fun j => hc.ι_map _ _ j)
  · intro h
    refine ⟨fun J _ _ => ?_⟩
    have : (colim (J := J) (C := A)).PreservesMonomorphisms := ⟨fun {F G} α _ =>
      h J F G α _ _ (colimit.isColimit F) (colimit.isColimit G)
        ((NatTrans.mono_iff_mono_app α).1 inferInstance)⟩
    exact hasExactColimitsOfShape_of_preservesMono (C := A) (J := J)

/-- An abelian category is a Grothendieck abelian category exactly when it is locally presentable
and the colimit of a small filtered system of monomorphisms is a monomorphism. -/
theorem isGrothendieckAbelian_iff_isLocallyPresentable_and_mono_map :
    IsGrothendieckAbelian.{w} A ↔ IsLocallyPresentable.{w} A ∧
      ∀ (J : Type w) [SmallCategory J] [IsFiltered J] (F G : J ⥤ A) (α : F ⟶ G)
        (c : Cocone F) (d : Cocone G) (hc : IsColimit c) (_ : IsColimit d),
        (∀ j, Mono (α.app j)) → Mono (hc.map d α) := by
  constructor
  · intro _
    exact ⟨HigherToposTheory.isLocallyPresentable_of_isGrothendieckAbelian A,
      (ab5OfSize_iff_mono_map A).1 inferInstance⟩
  · rintro ⟨_, h⟩
    have := HigherToposTheory.hasSeparator_of_isLocallyPresentable.{w} A
    have : HasFilteredColimitsOfSize.{w, w} A := ⟨fun J _ _ => inferInstance⟩
    exact { ab5OfSize := (ab5OfSize_iff_mono_map A).2 h }

end HigherAlgebra.GrothendieckAbelian
