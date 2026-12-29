module

public import HASpec.Ch01.S03.S01.I004
import HigherAlgebra.DGCategory.Enriched

public section

open HigherAlgebra

universe w v u

namespace HABook

/-- Higher Algebra, Remark 1.3.1.4. -/
theorem dgEnriched : HASpec.dgEnriched.{w, v, u} := by
  intro k _ _ _
  refine ⟨ModuleComplex.monoidalCategory.{v} k, fun {M N} => tensorMk M N, unitGen.{v} k,
    fun M N => ⟨(isTensor_tensorMk M N).1, (isTensor_tensorMk M N).2⟩,
    ⟨bijective_smul_unitGen, fun _ => subsingleton_unitComplex k⟩,
    fun _ _ _ _ φ ψ _ _ _ => tensorComplexMap_tensorMk φ ψ,
    fun _ _ _ _ _ _ _ _ _ => tensorComplexAssoc_tensorMk,
    fun _ _ x => ⟨tensorComplexLeftUnitor_tensorMk _ x, tensorComplexRightUnitor_tensorMk _ x⟩,
    fun C => ?_⟩
  intro Data IsDG data
  let forget (D : DGCategory.{w, max u v} k C) : Data := ⟨D.Map, fun _ _ _ _ _ _ => D.comp, D.one⟩
  have forget_injective : Function.Injective forget := by
    rintro ⟨Map, comp, one, _, _, _, _⟩ ⟨Map', comp', one', _, _, _, _⟩ h
    obtain rfl : Map = Map' := congrArg Sigma.fst h
    have h := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
    obtain rfl : @comp = @comp' := h.1
    obtain rfl : one = one' := h.2
    rfl
  refine ⟨⟨fun E E' h => (DGCategory.bijective_ofEnriched.{w, v}).1 (forget_injective h),
    fun S => ⟨fun ⟨leibniz, unit, assoc⟩ => ?_, ?_⟩⟩, fun E =>
      ⟨fun X Y => ⟨DGCategory.homElement_injective.{w, v} E,
        DGCategory.d_eq_zero_iff_exists_homElement.{w, v} E⟩,
        fun X => DGCategory.homElement_id.{w, v} E,
        fun X Y Z => DGCategory.homElement_comp.{w, v} E⟩⟩
  · obtain ⟨E, hE⟩ := (DGCategory.bijective_ofEnriched.{w, v}).2
      ⟨S.1, fun {X Y Z _ _ _} h => S.2.1 X Y Z h, S.2.2,
        fun {X Y Z _ _ _} h => leibniz X Y Z h, (unit _ _ _).1, (unit _ _ _).2,
        assoc _ _ _ _ _ _ _ _ _ _⟩
    exact ⟨E, congrArg forget hE⟩
  · rintro ⟨E, rfl⟩
    let D := DGCategory.ofEnriched.{w, v} E
    exact ⟨fun _ _ _ _ _ _ => D.leibniz, fun _ _ _ => ⟨D.comp_one, D.one_comp⟩,
      fun _ _ _ _ _ _ _ _ _ _ => D.assoc⟩

end HABook
