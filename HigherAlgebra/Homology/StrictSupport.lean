module

public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Complexes supported on an embedded complex shape

Let `e` be an embedding of a complex shape `c` in a complex shape `c'` such that two indices of
`c` are related exactly when their images are. A complex of shape `c'` which vanishes outside the
image of `e` is the extension by zero of its restriction to `c`. Hence restriction is an
equivalence from the full subcategory of these complexes to the complexes of shape `c`.

Mathlib provides the extension functor and proves that it is full and faithful.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HigherAlgebra.Homology

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (C : Type*) [Category* C] [HasZeroMorphisms C]

/-- The complexes of shape `c'` which vanish outside the image of the embedding `e`. -/
abbrev strictlySupported : ObjectProperty (HomologicalComplex C c') :=
  fun K => K.IsStrictlySupported e

variable [HasZeroObject C] [e.IsRelIff]

/-- Extending a complex by zero and restricting it again gives back the complex. -/
noncomputable def extendRestrictionIso :
    e.extendFunctor C ⋙ e.restrictionFunctor C ≅ 𝟭 (HomologicalComplex C c) :=
  have (K : HomologicalComplex C c) : IsIso (e.homRestrict (𝟙 (K.extend e))) := by
    have (i : ι) : IsIso ((e.homRestrict (𝟙 (K.extend e))).f i) := by
      rw [e.homRestrict_f _ rfl, HomologicalComplex.id_f, Category.id_comp]
      infer_instance
    exact HomologicalComplex.Hom.isIso_of_components _
  NatIso.ofComponents (fun K => @asIso _ _ _ _ _ (this K)) (fun {K L} f => by
    change HomologicalComplex.restrictionMap (HomologicalComplex.extendMap f e) e ≫
      e.homRestrict (𝟙 (L.extend e)) = e.homRestrict (𝟙 (K.extend e)) ≫ f
    rw [← e.homRestrict_precomp, ← e.homRestrict_comp_extendMap, Category.comp_id,
      Category.id_comp])

/-- A complex which vanishes outside the image of `e` is the extension of its restriction. -/
theorem nonempty_iso_extend_restriction (K : HomologicalComplex C c')
    [K.IsStrictlySupported e] : Nonempty (K ≅ (K.restriction e).extend e) := by
  have h : e.HasLift (𝟙 (K.restriction e)) := fun j hj i' hij =>
    (K.isZero_X_of_isStrictlySupported e i' (hj.notMem hij)).eq_of_src _ _
  have (i' : ι') : IsIso ((e.liftExtend _ h).f i') := by
    by_cases hi : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi
      rw [e.isIso_liftExtend_f_iff _ _ hi]
      infer_instance
    · have hi : ∀ i, e.f i ≠ i' := by simpa using hi
      exact (K.isZero_X_of_isStrictlySupported e i' hi).isIso
        ((K.restriction e).isZero_extend_X e i' hi) _
  have := HomologicalComplex.Hom.isIso_of_components (e.liftExtend _ h)
  exact ⟨asIso (e.liftExtend _ h)⟩

/-- Restriction along `e` is an equivalence from the complexes which vanish outside the image of
`e` to the complexes of shape `c`. -/
theorem isEquivalence_restrictionFunctor :
    ((strictlySupported e C).ι ⋙ e.restrictionFunctor C).IsEquivalence := by
  let G : HomologicalComplex C c ⥤ (strictlySupported e C).FullSubcategory :=
    (strictlySupported e C).lift (e.extendFunctor C)
      (fun K => inferInstanceAs ((K.extend e).IsStrictlySupported e))
  have : G.EssSurj := ⟨fun K => by
    have := K.property
    obtain ⟨i⟩ := nonempty_iso_extend_restriction e C K.obj
    exact ⟨K.obj.restriction e, ⟨(strictlySupported e C).isoMk i.symm⟩⟩⟩
  have : G.IsEquivalence := { }
  have : (G ⋙ (strictlySupported e C).ι ⋙ e.restrictionFunctor C).IsEquivalence :=
    Functor.isEquivalence_of_iso (extendRestrictionIso e C).symm
  exact Functor.isEquivalence_of_comp_left G _

end HigherAlgebra.Homology
