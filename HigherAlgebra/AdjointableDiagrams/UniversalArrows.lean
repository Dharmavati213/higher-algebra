module

public import HigherAlgebra.Quasicategories.AdjointableSquares
import HigherAlgebra.Quasicategories.TransformationComponents
import HigherToposTheory.Chapter7.LeftAdjointableSquares
import Mathlib.CategoryTheory.Adjunction.Comma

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

universe u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace HigherAlgebra.AdjointableDiagrams

/-! ### Ordinary categories -/

section Ordinary

variable {𝒜 : Type u₁} {ℬ : Type u₂} {𝒜' : Type u₃} {ℬ' : Type u₄} [Category.{v₁} 𝒜]
  [Category.{v₂} ℬ] [Category.{v₃} 𝒜'] [Category.{v₄} ℬ']

private theorem isUniversal_iff_isIso {L : ℬ ⥤ 𝒜} {R : 𝒜 ⥤ ℬ} (adj : L ⊣ R) {X : ℬ} {Y : 𝒜}
    (u : X ⟶ R.obj Y) :
    Nonempty (StructuredArrow.mk u).IsUniversal ↔ IsIso ((adj.homEquiv X Y).symm u) := by
  constructor
  · rintro ⟨h⟩
    let e := (mkInitialOfLeftAdjoint R adj X).uniqueUpToIso h
    have he : (adj.homEquiv X Y).symm u = e.hom.right := by
      rw [Equiv.symm_apply_eq, Adjunction.homEquiv_unit]
      exact (StructuredArrow.w e.hom).symm
    rw [he]
    exact inferInstanceAs (IsIso ((StructuredArrow.proj X R).map e.hom))
  · intro h
    exact ⟨(mkInitialOfLeftAdjoint R adj X).ofIso (StructuredArrow.isoMk
      (asIso ((adj.homEquiv X Y).symm u))
        ((adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv X Y).apply_symm_apply u)))⟩

private theorem isUniversal_iff_isIso' {L : ℬ ⥤ 𝒜} {R : 𝒜 ⥤ ℬ} (adj : L ⊣ R) {X : ℬ} {Y : 𝒜}
    (v : L.obj X ⟶ Y) :
    Nonempty (CostructuredArrow.mk v).IsUniversal ↔ IsIso (adj.homEquiv X Y v) := by
  constructor
  · rintro ⟨h⟩
    let e := h.uniqueUpToIso (mkTerminalOfRightAdjoint R adj Y)
    have he : adj.homEquiv X Y v = e.hom.left := by
      rw [← Equiv.eq_symm_apply, Adjunction.homEquiv_counit]
      exact (CostructuredArrow.w e.hom).symm
    rw [he]
    exact inferInstanceAs (IsIso ((CostructuredArrow.proj L Y).map e.hom))
  · intro h
    exact ⟨(mkTerminalOfRightAdjoint R adj Y).ofIso (CostructuredArrow.isoMk
      (asIso (adj.homEquiv X Y v))
        ((adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv X Y).symm_apply_apply v))).symm⟩

/-- An arrow `u : X ⟶ R.obj Y` is universal if and only if composition with `u` gives a bijection
from the morphisms `Y ⟶ Z` to the morphisms `X ⟶ R.obj Z` for all `Z`. -/
theorem nonempty_isUniversal_mk_iff_bijective {R : 𝒜 ⥤ ℬ} {X : ℬ} {Y : 𝒜} (u : X ⟶ R.obj Y) :
    Nonempty (StructuredArrow.mk u).IsUniversal ↔
      ∀ Z, Function.Bijective fun f : Y ⟶ Z ↦ u ≫ R.map f := by
  constructor
  · rintro ⟨h⟩ Z
    exact ⟨fun f g hfg ↦ h.hom_ext hfg, fun g ↦ ⟨h.desc (.mk g), h.fac (.mk g)⟩⟩
  · intro h
    choose d hd using fun Z : StructuredArrow X R ↦ (h Z.right).2 Z.hom
    exact ⟨IsInitial.ofUniqueHom (fun Z ↦ StructuredArrow.homMk (d Z) (hd Z)) fun Z m ↦
      StructuredArrow.ext _ _ ((h Z.right).1 ((StructuredArrow.w m).trans (hd Z).symm))⟩

/-- An arrow `v : L.obj X ⟶ Y` is couniversal if and only if composition with `v` gives a bijection
from the morphisms `Z ⟶ X` to the morphisms `L.obj Z ⟶ Y` for all `Z`. -/
theorem nonempty_isUniversal_mk_iff_bijective' {L : ℬ ⥤ 𝒜} {X : ℬ} {Y : 𝒜} (v : L.obj X ⟶ Y) :
    Nonempty (CostructuredArrow.mk v).IsUniversal ↔
      ∀ Z, Function.Bijective fun f : Z ⟶ X ↦ L.map f ≫ v := by
  constructor
  · rintro ⟨h⟩ Z
    exact ⟨fun f g hfg ↦ h.hom_ext hfg, fun g ↦ ⟨h.lift (.mk g), h.fac (.mk g)⟩⟩
  · intro h
    choose d hd using fun Z : CostructuredArrow L Y ↦ (h Z.left).2 Z.hom
    exact ⟨IsTerminal.ofUniqueHom (fun Z ↦ CostructuredArrow.homMk (d Z) (hd Z)) fun Z m ↦
      CostructuredArrow.ext _ _ ((h Z.left).1 ((CostructuredArrow.w m).trans (hd Z).symm))⟩

/-- Universal arrows stay universal when source and target are changed by isomorphisms. -/
theorem isUniversal_of_iso {R : 𝒜 ⥤ ℬ} {X X' : ℬ} {Y Y' : 𝒜} {u : X ⟶ R.obj Y}
    {u' : X' ⟶ R.obj Y'} (e : X ≅ X') (f : Y ≅ Y') (h : u ≫ R.map f.hom = e.hom ≫ u')
    (hu : Nonempty (StructuredArrow.mk u).IsUniversal) :
    Nonempty (StructuredArrow.mk u').IsUniversal := by
  rw [nonempty_isUniversal_mk_iff_bijective] at hu ⊢
  intro Z
  refine (Function.Bijective.of_comp_iff' (e.homFromEquiv (Z := R.obj Z)).symm.bijective _).1 ?_
  refine (Function.Bijective.of_comp_iff _ (f.homFromEquiv (Z := Z)).bijective).1 ?_
  convert hu Z using 2 with g
  simp [Iso.homFromEquiv, ← reassoc_of% h, ← Functor.map_comp]

/-- Couniversal arrows stay couniversal when source and target are changed by isomorphisms. -/
theorem isUniversal_of_iso' {L : ℬ ⥤ 𝒜} {X X' : ℬ} {Y Y' : 𝒜} {v : L.obj X ⟶ Y}
    {v' : L.obj X' ⟶ Y'} (e : X ≅ X') (f : Y ≅ Y') (h : v ≫ f.hom = L.map e.hom ≫ v')
    (hv : Nonempty (CostructuredArrow.mk v).IsUniversal) :
    Nonempty (CostructuredArrow.mk v').IsUniversal := by
  rw [nonempty_isUniversal_mk_iff_bijective'] at hv ⊢
  intro Z
  refine (Function.Bijective.of_comp_iff _ (e.homToEquiv (Z := Z)).bijective).1 ?_
  convert (f.homToEquiv (Z := L.obj Z)).bijective.comp (hv Z) using 1
  ext g
  simp [h]

private theorem isLeftAdjointable_iff_isUniversal {P : 𝒜 ⥤ 𝒜'} {R : 𝒜 ⥤ ℬ} {Q : ℬ ⥤ ℬ'}
    {R' : 𝒜' ⥤ ℬ'} {L : ℬ ⥤ 𝒜} {L' : ℬ' ⥤ 𝒜'} (adj : L ⊣ R) (adj' : L' ⊣ R') (η : R ⋙ Q ≅ P ⋙ R') :
    IsLeftAdjointable η ↔ ∀ (X : ℬ) (Y : 𝒜) (u : X ⟶ R.obj Y),
      Nonempty (StructuredArrow.mk u).IsUniversal →
        Nonempty (StructuredArrow.mk (T := R') (Y := P.obj Y)
          (Q.map u ≫ η.hom.app Y)).IsUniversal := by
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj' adj, NatTrans.isIso_iff_isIso_app]
  have key (X : ℬ) : (pushPullTransform adj' adj η.hom).app X =
      (adj'.homEquiv (Q.obj X) (P.obj (L.obj X))).symm
        (Q.map (adj.unit.app X) ≫ η.hom.app (L.obj X)) := by
    rw [pushPullTransform_app, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  constructor
  · intro h X Y u hu
    have h' := (isUniversal_iff_isIso adj' (Y := P.obj (L.obj X)) _).2 (key X ▸ h X)
    have hu' := (isUniversal_iff_isIso adj u).1 hu
    refine isUniversal_of_iso (Iso.refl _) (P.mapIso (asIso ((adj.homEquiv X Y).symm u))) ?_ h'
    have e : adj.unit.app X ≫ R.map ((adj.homEquiv X Y).symm u) = u :=
      (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv X Y).apply_symm_apply u)
    have hn := η.hom.naturality ((adj.homEquiv X Y).symm u)
    simp only [Functor.comp_map] at hn
    simp only [Functor.mapIso_hom, asIso_hom, Iso.refl_hom, Category.id_comp, Category.assoc, ← hn]
    rw [← Functor.map_comp_assoc, e]
  · intro h X
    rw [key]
    exact (isUniversal_iff_isIso adj' (Y := P.obj (L.obj X)) _).1
      (h _ _ _ ⟨mkInitialOfLeftAdjoint R adj X⟩)

private theorem isIso_mateEquiv_iff_isUniversal {P : 𝒜 ⥤ 𝒜'} {L : 𝒜 ⥤ ℬ} {Q : ℬ ⥤ ℬ'}
    {L' : 𝒜' ⥤ ℬ'} {R : ℬ ⥤ 𝒜} {R' : ℬ' ⥤ 𝒜'} (adj : L ⊣ R) (adj' : L' ⊣ R')
    (η : TwoSquare P L L' Q) :
    IsIso (show R ⋙ P ⟶ Q ⋙ R' from mateEquiv adj adj' η) ↔
      ∀ (X : 𝒜) (Y : ℬ) (v : L.obj X ⟶ Y), Nonempty (CostructuredArrow.mk v).IsUniversal →
        Nonempty (CostructuredArrow.mk (S := L') (Y := P.obj X)
          (η.app X ≫ Q.map v)).IsUniversal := by
  rw [NatTrans.isIso_iff_isIso_app]
  have key (Y : ℬ) : (show R ⋙ P ⟶ Q ⋙ R' from mateEquiv adj adj' η).app Y =
      adj'.homEquiv (P.obj (R.obj Y)) (Q.obj Y) (η.app (R.obj Y) ≫ Q.map (adj.counit.app Y)) := by
    simp [mateEquiv, Adjunction.homEquiv_unit]
  constructor
  · intro h X Y v hv
    have h' := (isUniversal_iff_isIso' adj' (X := P.obj (R.obj Y)) _).2 (key Y ▸ h Y)
    have hv' := (isUniversal_iff_isIso' adj v).1 hv
    refine isUniversal_of_iso' (P.mapIso (asIso (adj.homEquiv X Y v)).symm) (Iso.refl _) ?_ h'
    have e : L.map (adj.homEquiv X Y v) ≫ adj.counit.app Y = v :=
      (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv X Y).symm_apply_apply v)
    have e' : L.map (inv (adj.homEquiv X Y v)) ≫ v = adj.counit.app Y := by
      refine (congrArg (L.map (inv (adj.homEquiv X Y v)) ≫ ·) e.symm).trans ?_
      rw [← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    have hn := η.naturality (inv (adj.homEquiv X Y v))
    simp only [Functor.comp_map] at hn
    simp only [Functor.mapIso_hom, Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.comp_id]
    rw [reassoc_of% hn, ← Functor.map_comp, e']
  · intro h Y
    rw [key]
    exact (isUniversal_iff_isIso' adj' (X := P.obj (R.obj Y)) _).1
      (h _ _ _ ⟨mkTerminalOfRightAdjoint R adj Y⟩)

end Ordinary

/-! ### Quasicategories -/

section Quasicategories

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

end Quasicategories

end HigherAlgebra.AdjointableDiagrams
