module

public import HigherAlgebra.Quasicategories.AdjointableSquares
import HigherAlgebra.CategoryTheory.UniversalArrows
import HigherAlgebra.Quasicategories.TransformationComponents
import HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
# Adjointable squares and universal arrows

An arrow `u : X ⟶ R.obj Y` is universal if it is initial among the arrows from `X` to values of `R`.
We show that a square of ∞-categories is left adjointable if and only if its horizontal functors
have left adjoints and the square preserves universal arrows (`leftAdjointable_iff_isUniversal`),
and we show the dual statement (`rightAdjointable_iff_isUniversal`). No choice of adjoints or units
appears in these conditions.
-/

public section

open CategoryTheory HigherToposTheory Limits Opposite
open HigherAlgebra.Quasicategories
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {C D C' D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory]
  [D'.Quasicategory] {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'} {G' : C' ⟶ D'}
  {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')}

/-- A square of quasicategories is left adjointable if and only if `G` and `G'` have left adjoints
and the square sends arrows that are universal for `G` to arrows that are universal for `G'`. -/
theorem leftAdjointable_iff_isUniversal :
    LeftAdjointable α ↔ (∃ F : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ∧
      (∃ F' : D' ⟶ C', IsQuasicategoryLeftAdjoint F' G') ∧
        ∀ (d : D _⦋0⦌) (c : C _⦋0⦌) (u : mk d ⟶ (mapHomotopyCategory G).obj (mk c)),
          Nonempty (StructuredArrow.mk u).IsUniversal →
            Nonempty (StructuredArrow.mk (T := mapHomotopyCategory G') (Y := mk (U.app _ c))
              ((mapHomotopyCategory V).map u ≫ natTransComponent α.hom c)).IsUniversal := by
  rw [leftAdjointable_iff]
  refine and_congr_right fun hG ↦ and_congr_right fun hG' ↦ ?_
  simp only [isQuasicategoryLeftAdjoint_iff_exists_unitTransformation] at hG hG'
  obtain ⟨F, η, hη⟩ := hG
  obtain ⟨F', η', hη'⟩ := hG'
  obtain ⟨adj, -⟩ := exists_adjunction_natTransComponent hη
  obtain ⟨adj', -⟩ := exists_adjunction_natTransComponent hη'
  rw [isLeftAdjointable_iff_isUniversal adj adj']
  constructor
  · intro h d c u hu
    have := h _ _ u hu
    rwa [homotopySquareIso_hom_app] at this
  · intro h X Y u hu
    induction X using SSet.HomotopyCategory.rec with
    | mk d =>
      induction Y using SSet.HomotopyCategory.rec with
      | mk c =>
        rw [homotopySquareIso_hom_app]
        exact h d c u hu

/-- A square of quasicategories is right adjointable if and only if `G` and `G'` have right adjoints
and the inverse of the square sends arrows that are couniversal for `G` to arrows that are
couniversal for `G'`. -/
theorem rightAdjointable_iff_isUniversal :
    RightAdjointable α ↔ (∃ H : D ⟶ C, IsQuasicategoryLeftAdjoint G H) ∧
      (∃ H' : D' ⟶ C', IsQuasicategoryLeftAdjoint G' H') ∧
        ∀ (c : C _⦋0⦌) (d : D _⦋0⦌) (v : (mapHomotopyCategory G).obj (mk c) ⟶ mk d),
          Nonempty (CostructuredArrow.mk v).IsUniversal →
            Nonempty (CostructuredArrow.mk (S := mapHomotopyCategory G') (Y := mk (U.app _ c))
              (natTransComponent α.inv c ≫ (mapHomotopyCategory V).map v)).IsUniversal := by
  rw [rightAdjointable_iff]
  refine and_congr_right fun hG ↦ and_congr_right fun hG' ↦ ?_
  simp only [isQuasicategoryLeftAdjoint_iff_exists_unitTransformation] at hG hG'
  obtain ⟨F, η, hη⟩ := hG
  obtain ⟨F', η', hη'⟩ := hG'
  obtain ⟨adj, -⟩ := exists_adjunction_natTransComponent hη
  obtain ⟨adj', -⟩ := exists_adjunction_natTransComponent hη'
  constructor
  · rintro ⟨R, R', a, a', h⟩ c d v hv
    have := (isIso_mateEquiv_iff_isUniversal a a' _).1 h _ _ v hv
    rwa [homotopySquareIso_inv_app] at this
  · intro h
    refine ⟨_, _, adj, adj', (isIso_mateEquiv_iff_isUniversal adj adj' _).2 fun X Y v hv ↦ ?_⟩
    induction X using SSet.HomotopyCategory.rec with
    | mk c =>
      induction Y using SSet.HomotopyCategory.rec with
      | mk d =>
        rw [homotopySquareIso_inv_app]
        exact h c d v hv

/-- The identity isomorphism of two equal functors does not change the underlying edge. -/
theorem exists_edge_eqToHom {C D : SSet.{u}} [D.Quasicategory] {f₁ f₂ : C ⟶ D} (h : f₁ = f₂)
    (x : C _⦋0⦌) {y : D _⦋0⦌} (v : SSet.Edge y (f₁.app _ x)) :
    ∃ v' : SSet.Edge y (f₂.app _ x), v'.edge = v.edge ∧
      SSet.HomotopyCategory.homMk v ≫ natTransComponent
        (eqToIso (congrArg functorHomotopyObj h)).hom x = SSet.HomotopyCategory.homMk v' := by
  subst h
  exact ⟨v, rfl, (congrArg (SSet.HomotopyCategory.homMk v ≫ ·) (natTransComponent_id f₁ x)).trans
    (Category.comp_id _)⟩

end HigherAlgebra.Quasicategories
