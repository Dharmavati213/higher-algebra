module

public import HigherAlgebra.Homology.StrictSupport
public import Mathlib.Algebra.Homology.Embedding.TruncLE
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Truncations as adjoints

Let `e` be an embedding of a complex shape `c` in a complex shape `c'`. If the image of `e` is
stable under predecessors, Mathlib constructs for a complex `K` of shape `c'` the subcomplex
`K.truncLE e`, with inclusion `K.ιTruncLE e`. This file shows that this truncation is right
adjoint to the inclusion of the complexes which vanish outside the image of `e`. In a degree on
the boundary of the image the inclusion is a kernel of the differential of `K`, and in the other
degrees of the image it is an isomorphism. By uniqueness of adjoints the counit of every right
adjoint has these properties.

If the image of `e` is stable under successors, the dual statements hold for the quotient
`K.truncGE e` and for left adjoints.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HigherAlgebra.Homology

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

section Terms

variable (K : HomologicalComplex C c') [∀ i', K.HasHomology i'] {i : ι} {i' : ι'}

/-- The projection to the upper truncation is an isomorphism in the degrees of the image which
are not on the boundary. -/
theorem isIso_πTruncGE_f [e.IsTruncGE] (h : e.f i = i') (hi : ¬ e.BoundaryGE i) :
    IsIso ((K.πTruncGE e).f i') :=
  (e.isIso_liftExtend_f_iff _ _ h).2 (K.isIso_restrictionToTruncGE' e i hi)

/-- The inclusion of the lower truncation is an isomorphism in the degrees of the image which are
not on the boundary. -/
theorem isIso_ιTruncLE_f [e.IsTruncLE] (h : e.f i = i') (hi : ¬ e.BoundaryLE i) :
    IsIso ((K.ιTruncLE e).f i') := by
  have := isIso_πTruncGE_f e.op K.op (i := i) h (by simpa)
  exact inferInstanceAs (IsIso ((K.op.πTruncGE e.op).f i').unop)

/-- In a degree on the boundary the projection to the upper truncation is the projection to the
opcycles, up to an isomorphism. -/
theorem πTruncGE_f_eq [e.IsTruncGE] (h : e.f i = i') (hi : e.BoundaryGE i) :
    (K.πTruncGE e).f i' = K.pOpcycles i' ≫ (K.truncGEXIsoOpcycles e h hi).inv := by
  rw [HomologicalComplex.πTruncGE, e.liftExtend_f _ _ h,
    K.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv e h hi]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- In a degree on the boundary the inclusion of the lower truncation is the inclusion of the
cycles, up to an isomorphism. -/
theorem ιTruncLE_f_eq [e.IsTruncLE] (h : e.f i = i') (hi : e.BoundaryLE i) :
    (K.ιTruncLE e).f i' = (K.truncLEXIsoCycles e h hi).hom ≫ K.iCycles i' := by
  apply Quiver.Hom.op_inj
  have w : K.op.pOpcycles i' ≫ (K.opcyclesOpIso i').hom = (K.iCycles i').op :=
    (K.sc i').op_pOpcycles_opcyclesOpIso_hom
  refine (πTruncGE_f_eq e.op K.op (i := i) h (by simpa)).trans ?_
  rw [op_comp, ← w, Category.assoc]
  exact congrArg _ (Iso.hom_inv_id_assoc (K.opcyclesOpIso i') _).symm

/-- In a degree on the boundary the projection to the upper truncation is a cokernel of the
incoming differential. -/
theorem nonempty_isColimit_πTruncGE_f [e.IsTruncGE] (h : e.f i = i') (hi : e.BoundaryGE i)
    {j' : ι'} (hj : c'.Rel j' i') :
    ∃ w : K.d j' i' ≫ (K.πTruncGE e).f i' = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ ((K.πTruncGE e).f i') w)) :=
  ⟨by simp [πTruncGE_f_eq e K h hi],
    ⟨IsColimit.ofIsoColimit (K.opcyclesIsCokernel j' i' (c'.prev_eq' hj))
      (Cofork.ext (K.truncGEXIsoOpcycles e h hi).symm (πTruncGE_f_eq e K h hi).symm)⟩⟩

/-- In a degree on the boundary the inclusion of the lower truncation is a kernel of the outgoing
differential. -/
theorem nonempty_isLimit_ιTruncLE_f [e.IsTruncLE] (h : e.f i = i') (hi : e.BoundaryLE i)
    {j' : ι'} (hj : c'.Rel i' j') :
    ∃ w : (K.ιTruncLE e).f i' ≫ K.d i' j' = 0,
      Nonempty (IsLimit (KernelFork.ofι ((K.ιTruncLE e).f i') w)) :=
  ⟨by simp [ιTruncLE_f_eq e K h hi],
    ⟨IsLimit.ofIsoLimit (K.cyclesIsKernel i' j' (c'.next_eq' hj))
      (Fork.ext (K.truncLEXIsoCycles e h hi).symm (by simp [ιTruncLE_f_eq e K h hi]))⟩⟩

end Terms

section Adjunction

variable (C) [CategoryWithHomology C]

/-- The lower truncation is right adjoint to the inclusion of the complexes which vanish outside
the image of `e`. The counit is the inclusion `K.ιTruncLE e`. -/
noncomputable def truncLEAdjunction [e.IsTruncLE] :
    (strictlySupported e C).ι ⊣ (strictlySupported e C).lift (e.truncLEFunctor C)
      (fun K => inferInstanceAs ((K.truncLE e).IsStrictlySupported e)) :=
  have (N : (strictlySupported e C).FullSubcategory) : N.obj.IsStrictlySupported e := N.property
  { unit :=
      { app N := (strictlySupported e C).homMk
          (inv (N.obj.ιTruncLE e) : N.obj ⟶ N.obj.truncLE e)
        naturality N N' f := by
          ext1
          change f.hom ≫ inv (N'.obj.ιTruncLE e) =
            inv (N.obj.ιTruncLE e) ≫ HomologicalComplex.truncLEMap f.hom e
          simp [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq] }
    counit := e.ιTruncLENatTrans C
    left_triangle_components N := IsIso.inv_hom_id (N.obj.ιTruncLE e)
    right_triangle_components K := by
      ext1
      change inv ((K.truncLE e).ιTruncLE e) ≫
        HomologicalComplex.truncLEMap (K.ιTruncLE e) e = 𝟙 _
      rw [← cancel_mono (K.ιTruncLE e)]
      simp }

/-- The upper truncation is left adjoint to the inclusion of the complexes which vanish outside
the image of `e`. The unit is the projection `K.πTruncGE e`. -/
noncomputable def truncGEAdjunction [e.IsTruncGE] :
    (strictlySupported e C).lift (e.truncGEFunctor C)
      (fun K => inferInstanceAs ((K.truncGE e).IsStrictlySupported e)) ⊣
        (strictlySupported e C).ι :=
  have (N : (strictlySupported e C).FullSubcategory) : N.obj.IsStrictlySupported e := N.property
  { unit := e.πTruncGENatTrans C
    counit :=
      { app N := (strictlySupported e C).homMk
          (inv (N.obj.πTruncGE e) : N.obj.truncGE e ⟶ N.obj)
        naturality N N' f := by
          ext1
          change HomologicalComplex.truncGEMap f.hom e ≫ inv (N'.obj.πTruncGE e) =
            inv (N.obj.πTruncGE e) ≫ f.hom
          simp [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq] }
    left_triangle_components K := by
      ext1
      change HomologicalComplex.truncGEMap (K.πTruncGE e) e ≫
        inv ((K.truncGE e).πTruncGE e) = 𝟙 _
      rw [← cancel_epi (K.πTruncGE e)]
      simp
    right_triangle_components N := IsIso.hom_inv_id (N.obj.πTruncGE e) }

variable {C}

/-- The counit of every right adjoint of the inclusion is the inclusion of the lower truncation,
up to an isomorphism. -/
theorem exists_iso_comp_ιTruncLE_eq_counit [e.IsTruncLE]
    {τ : HomologicalComplex C c' ⥤ (strictlySupported e C).FullSubcategory}
    (adj : (strictlySupported e C).ι ⊣ τ) (K : HomologicalComplex C c') :
    ∃ i : (τ.obj K).obj ≅ K.truncLE e, i.hom ≫ K.ιTruncLE e = adj.counit.app K :=
  ⟨(strictlySupported e C).ι.mapIso ((adj.rightAdjointUniq (truncLEAdjunction e C)).app K),
    adj.rightAdjointUniq_hom_app_counit (truncLEAdjunction e C) K⟩

/-- The unit of every left adjoint of the inclusion is the projection to the upper truncation, up
to an isomorphism. -/
theorem exists_πTruncGE_comp_iso_eq_unit [e.IsTruncGE]
    {τ : HomologicalComplex C c' ⥤ (strictlySupported e C).FullSubcategory}
    (adj : τ ⊣ (strictlySupported e C).ι) (K : HomologicalComplex C c') :
    ∃ i : K.truncGE e ≅ (τ.obj K).obj, K.πTruncGE e ≫ i.hom = adj.unit.app K :=
  ⟨(strictlySupported e C).ι.mapIso (((truncGEAdjunction e C).leftAdjointUniq adj).app K),
    Adjunction.unit_leftAdjointUniq_hom_app (truncGEAdjunction e C) adj K⟩

/-- For every right adjoint of the inclusion, the counit is an isomorphism in the degrees of the
image which are not on the boundary. In a degree on the boundary it is a kernel of the outgoing
differential. -/
theorem counit_f_of_adjunction [e.IsTruncLE]
    {τ : HomologicalComplex C c' ⥤ (strictlySupported e C).FullSubcategory}
    (adj : (strictlySupported e C).ι ⊣ τ) (K : HomologicalComplex C c') {i : ι} {i' : ι'}
    (h : e.f i = i') :
    let ε : (τ.obj K).obj ⟶ K := adj.counit.app K
    (¬ e.BoundaryLE i → IsIso (ε.f i')) ∧
      (e.BoundaryLE i → ∀ j' : ι', c'.Rel i' j' → ∃ w : ε.f i' ≫ K.d i' j' = 0,
        Nonempty (IsLimit (KernelFork.ofι (ε.f i') w))) := by
  intro ε
  obtain ⟨φ, hφ⟩ : ∃ φ : (τ.obj K).obj ≅ K.truncLE e, φ.hom ≫ K.ιTruncLE e = ε :=
    exists_iso_comp_ιTruncLE_eq_counit e adj K
  have hf : ε.f i' = φ.hom.f i' ≫ (K.ιTruncLE e).f i' := by
    rw [← hφ, HomologicalComplex.comp_f]
  refine ⟨fun hi => ?_, fun hi j' hj => ?_⟩
  · have := isIso_ιTruncLE_f e K h hi
    rw [hf]
    infer_instance
  · obtain ⟨w, ⟨l⟩⟩ := nonempty_isLimit_ιTruncLE_f e K h hi hj
    exact ⟨by rw [hf, Category.assoc, w, comp_zero], ⟨l.ofIsoLimit
      (Fork.ext ((HomologicalComplex.eval C c' i').mapIso φ).symm (by
        simp [hf, ← HomologicalComplex.comp_f_assoc]))⟩⟩

/-- For every left adjoint of the inclusion, the unit is an isomorphism in the degrees of the
image which are not on the boundary. In a degree on the boundary it is a cokernel of the incoming
differential. -/
theorem unit_f_of_adjunction [e.IsTruncGE]
    {τ : HomologicalComplex C c' ⥤ (strictlySupported e C).FullSubcategory}
    (adj : τ ⊣ (strictlySupported e C).ι) (K : HomologicalComplex C c') {i : ι} {i' : ι'}
    (h : e.f i = i') :
    let η : K ⟶ (τ.obj K).obj := adj.unit.app K
    (¬ e.BoundaryGE i → IsIso (η.f i')) ∧
      (e.BoundaryGE i → ∀ j' : ι', c'.Rel j' i' → ∃ w : K.d j' i' ≫ η.f i' = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ (η.f i') w))) := by
  intro η
  obtain ⟨φ, hφ⟩ : ∃ φ : K.truncGE e ≅ (τ.obj K).obj, K.πTruncGE e ≫ φ.hom = η :=
    exists_πTruncGE_comp_iso_eq_unit e adj K
  have hf : η.f i' = (K.πTruncGE e).f i' ≫ φ.hom.f i' := by
    rw [← hφ, HomologicalComplex.comp_f]
  refine ⟨fun hi => ?_, fun hi j' hj => ?_⟩
  · have := isIso_πTruncGE_f e K h hi
    rw [hf]
    infer_instance
  · obtain ⟨w, ⟨l⟩⟩ := nonempty_isColimit_πTruncGE_f e K h hi hj
    exact ⟨by rw [hf, reassoc_of% w, zero_comp], ⟨l.ofIsoColimit
      (Cofork.ext ((HomologicalComplex.eval C c' i').mapIso φ) (by simp [hf]))⟩⟩

end Adjunction

end HigherAlgebra.Homology
