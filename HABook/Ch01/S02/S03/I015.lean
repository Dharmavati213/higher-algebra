module

public import HASpec.Ch01.S02.S03.I015
import HigherAlgebra.DoldKan.MooreComplex
import HigherAlgebra.Limits.KernelFamily

public section

open CategoryTheory CategoryTheory.Limits
open HigherAlgebra.DoldKan HigherAlgebra.DoldKan.Normalization HigherAlgebra.Limits

universe v u

namespace HABook

/-- Higher Algebra, Remark 1.2.3.15. A quasi-inverse `N` of the Dold–Kan construction makes `N X` a
normalization of `X`, so it is given by the common kernels of the higher faces. -/
theorem normalizedKernel : HASpec.normalizedKernel.{v, u} := by
  constructor
  · intro A _ _ _ _ DK
    have : DK.IsEquivalence := isEquivalence_Γ₀
    refine ⟨⟨DK.inv, ⟨DK.asEquivalence.counitIso⟩⟩, ?_⟩
    intro N e u
    have hu : u = fun X n => (ofQuasiInverse e X).i.f n :=
      funext₂ fun X n => (ofQuasiInverse_i_f e X n).symm
    clear_value u
    subst hu
    refine ⟨⟨compIso e⟩, fun X => (ofQuasiInverse e X).isIso_i_f_zero, fun X n => ?_,
      fun X n Y => ⟨fun f g h => ?_, (ofQuasiInverse e X).exists_comp_i_f_iff n⟩,
      inclusion e, fun _ _ => rfl, fun X => mono_of_mono_fac (ofQuasiInverse e X).retract⟩
    · exact (isKernel_biproductLift_iff _ _).2 ⟨(ofQuasiInverse e X).mono_i_f _,
        fun _ => (ofQuasiInverse e X).exists_comp_i_f_iff n⟩
    · have := (ofQuasiInverse e X).mono_i_f (n + 1)
      exact (cancel_mono _).1 h
  · intro A _ _ DK N e
    refine ⟨natIso (F := 𝟭 _) (ofQuasiInverse e) moore (fun _ _ => ofQuasiInverse_naturality e)
      (fun _ _ => moore_naturality), fun X n => ?_⟩
    rw [← ofQuasiInverse_i_f, ← moore_i_f]
    exact HomologicalComplex.congr_hom ((ofQuasiInverse e X).iso_hom_i (moore X)) n

end HABook
