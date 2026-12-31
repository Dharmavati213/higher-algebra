module

public import HigherAlgebra.AdjointableDiagrams.UniversalArrows
public import HigherAlgebra.Quasicategories.AdjointableSquarePasting
import HigherAlgebra.Quasicategories.TransformationComponents
import HigherToposTheory.Chapter7.LeftAdjointableSquares
import HigherToposTheory.Chapter7.ProperGeometricMorphismStability
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness

/-!
# Changing adjointable squares by isomorphisms and equivalences

A square of ∞-categories that commutes up to an isomorphism stays left or right adjointable if its
vertical functors are replaced by isomorphic ones (`LeftAdjointable.of_vertical_iso`,
`RightAdjointable.of_vertical_iso`). A square whose vertical functors are equivalences is left
adjointable as soon as its first horizontal functor has a left adjoint
(`leftAdjointable_of_categoricalEquivalences`), and similarly for right adjoints. The first two
statements follow from the description of adjointable squares by universal arrows.
-/

public section

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

section

variable {C D C' D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory]
  [D'.Quasicategory] {G : C ⟶ D} {U U₁ : C ⟶ C'} {V V₁ : D ⟶ D'} {G' : C' ⟶ D'}

private theorem comp_inv_eq {ℬ : Type*} [Category* ℬ] {P P' Q Q' R R' : ℬ} {v : P ⟶ Q} {w : P' ⟶ Q'}
    (p : P ≅ P') (q : Q ≅ Q') (r : R ≅ R') {c : Q ⟶ R} {a : Q' ⟶ R'}
    (h₁ : v ≫ q.hom = p.hom ≫ w) (h : c ≫ r.hom = q.hom ≫ a) :
    (w ≫ a) ≫ r.inv = p.inv ≫ v ≫ c := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, ← h₁, Iso.comp_inv_eq]
  simp only [Category.assoc, h]

private noncomputable def componentIso {K Y : SSet.{u}} [K.Quasicategory] [Y.Quasicategory]
    {f g : K ⟶ Y} (φ : functorHomotopyObj f ≅ functorHomotopyObj g) (x : K _⦋0⦌) :
    mk (f.app (op ⦋0⦌) x) ≅ mk (g.app (op ⦋0⦌) x) where
  hom := natTransComponent φ.hom x
  inv := natTransComponent φ.inv x
  hom_inv_id := by rw [← natTransComponent_comp, φ.hom_inv_id, natTransComponent_id]
  inv_hom_id := by rw [← natTransComponent_comp, φ.inv_hom_id, natTransComponent_id]

/-- A square stays left adjointable when its vertical functors are changed by isomorphisms. -/
theorem LeftAdjointable.of_vertical_iso
    {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')}
    {γ : functorHomotopyObj (G ≫ V₁) ≅ functorHomotopyObj (U₁ ≫ G')} (hα : LeftAdjointable α)
    (φ : functorHomotopyObj U₁ ≅ functorHomotopyObj U)
    (ψ : functorHomotopyObj V₁ ≅ functorHomotopyObj V)
    (h : ∀ x : C _⦋0⦌,
      natTransComponent γ.hom x ≫ (mapHomotopyCategory G').map (natTransComponent φ.hom x) =
        natTransComponent ψ.hom (G.app _ x) ≫ natTransComponent α.hom x) :
    LeftAdjointable γ := by
  rw [leftAdjointable_iff_isUniversal] at hα ⊢
  obtain ⟨hG, hG', hα⟩ := hα
  refine ⟨hG, hG', fun d c u hu ↦ ?_⟩
  exact isUniversal_of_iso (componentIso ψ d).symm (componentIso φ c).symm
    (comp_inv_eq (componentIso ψ d) (componentIso ψ (G.app _ c))
      ((mapHomotopyCategory G').mapIso (componentIso φ c))
      (natTransComponent_naturality ψ.hom u) (h c)) (hα d c u hu)

/-- A square stays right adjointable when its vertical functors are changed by isomorphisms. -/
theorem RightAdjointable.of_vertical_iso
    {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')}
    {γ : functorHomotopyObj (G ≫ V₁) ≅ functorHomotopyObj (U₁ ≫ G')} (hα : RightAdjointable α)
    (φ : functorHomotopyObj U₁ ≅ functorHomotopyObj U)
    (ψ : functorHomotopyObj V₁ ≅ functorHomotopyObj V)
    (h : ∀ x : C _⦋0⦌,
      natTransComponent γ.hom x ≫ (mapHomotopyCategory G').map (natTransComponent φ.hom x) =
        natTransComponent ψ.hom (G.app _ x) ≫ natTransComponent α.hom x) :
    RightAdjointable γ := by
  rw [rightAdjointable_iff_isUniversal] at hα ⊢
  obtain ⟨hG, hG', hα⟩ := hα
  refine ⟨hG, hG', fun c d v hv ↦ ?_⟩
  refine isUniversal_of_iso' (componentIso φ c).symm (componentIso ψ d).symm ?_ (hα c d v hv)
  exact comp_inv_eq ((mapHomotopyCategory G').mapIso (componentIso φ c))
    (componentIso ψ (G.app _ c)) (componentIso ψ d)
    (by
      refine (Iso.inv_comp_eq (componentIso γ c)).2 ?_
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact (Iso.eq_comp_inv (componentIso α c)).2 (h c).symm)
    (natTransComponent_naturality ψ.hom v)

private theorem exists_adjoints_of_square
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G'))
    (hU : categoricalEquivalences U) (hV : categoricalEquivalences V) :
    ((∃ F, IsQuasicategoryLeftAdjoint F G) → ∃ F', IsQuasicategoryLeftAdjoint F' G') ∧
      ((∃ H, IsQuasicategoryLeftAdjoint G H) → ∃ H', IsQuasicategoryLeftAdjoint G' H') := by
  obtain ⟨U', hU, hU'⟩ := (categoricalEquivalences_iff_exists_inverse U).1 hU
  obtain ⟨V', hV, hV'⟩ := (categoricalEquivalences_iff_exists_inverse V).1 hV
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at hU hU' hV hV'
  have h : AreHomotopic (U' ≫ G ≫ V) G' := by
    have h₁ : AreHomotopic (G ≫ V) (U ≫ G') := (areHomotopic_iff_nonempty_iso _ _).2 ⟨α⟩
    refine (AreHomotopic.comp_left U' h₁).trans ?_
    have := AreHomotopic.comp_right G' hU'
    rwa [Category.assoc, Category.id_comp] at this
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨_, (isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_comp _ _ _ _
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id hV' hV) hF)
        (isQuasicategoryLeftAdjoint_of_areHomotopic_id hU hU')).of_areHomotopic_right h⟩
  · rintro ⟨H, hH⟩
    exact ⟨_, (isQuasicategoryLeftAdjoint_comp _ _ _ _
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id hU' hU)
      (isQuasicategoryLeftAdjoint_comp _ _ _ _
        hH (isQuasicategoryLeftAdjoint_of_areHomotopic_id hV hV'))).of_areHomotopic_left h⟩

private theorem isEquivalence_mapHomotopyCategory {K Y : SSet.{u}} [K.Quasicategory]
    [Y.Quasicategory] {f : K ⟶ Y} (hf : categoricalEquivalences f) :
    (mapHomotopyCategory f).IsEquivalence :=
  ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    hf).isEquivalence_mapHomotopyCategory

/-- If the vertical functors of a square are equivalences and `G` has a left adjoint, then the
square is left adjointable. -/
theorem leftAdjointable_of_categoricalEquivalences
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G'))
    (hU : categoricalEquivalences U) (hV : categoricalEquivalences V)
    (hG : ∃ F, IsQuasicategoryLeftAdjoint F G) : LeftAdjointable α := by
  refine leftAdjointable_iff.2 ⟨hG, (exists_adjoints_of_square α hU hV).1 hG, ?_⟩
  simp only [isQuasicategoryLeftAdjoint_iff_exists_unitTransformation] at hG
  obtain ⟨F, η, hη⟩ := hG
  obtain ⟨adj, -⟩ := exists_adjunction_natTransComponent hη
  have := isEquivalence_mapHomotopyCategory hU
  have := isEquivalence_mapHomotopyCategory hV
  exact isLeftAdjointable_of_isEquivalence_vertical_of_adjunction_top adj _

/-- If the vertical functors of a square are equivalences and `G` has a right adjoint, then the
square is right adjointable. -/
theorem rightAdjointable_of_categoricalEquivalences
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G'))
    (hU : categoricalEquivalences U) (hV : categoricalEquivalences V)
    (hG : ∃ H, IsQuasicategoryLeftAdjoint G H) : RightAdjointable α := by
  have key {K Y : SSet.{u}} [K.Quasicategory] [Y.Quasicategory] {f : K ⟶ Y}
      (hf : categoricalEquivalences f) : ∃ F, IsQuasicategoryLeftAdjoint F f := by
    obtain ⟨g, h, h'⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at h h'
    exact ⟨g, isQuasicategoryLeftAdjoint_of_areHomotopic_id h' h⟩
  refine (leftAdjointable_iff_rightAdjointable_symm (α := α.symm) (key hU) (key hV) hG
    ((exists_adjoints_of_square α hU hV).2 hG)).1 (leftAdjointable_iff.2 ⟨key hU, key hV, ?_⟩)
  have := isEquivalence_mapHomotopyCategory hU
  have := isEquivalence_mapHomotopyCategory hV
  exact isLeftAdjointable_of_isEquivalence _

end

end HigherAlgebra.AdjointableDiagrams
