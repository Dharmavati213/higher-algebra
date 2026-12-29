module

public import HASpec.Ch01.S02.S03.I016
import HigherAlgebra.DoldKan.QuasiInverse
import HigherAlgebra.Limits.KernelFamily
import HigherAlgebra.SimplexCategory.CodimensionOne

public section

open CategoryTheory CategoryTheory.Limits
open HigherAlgebra.DoldKan HigherAlgebra.DoldKan.Normalization HigherAlgebra.Limits

universe v u

namespace HABook

/-- Higher Algebra, Remark 1.2.3.16. A quasi-inverse `N` of the Dold–Kan construction makes `N X` a
normalization of `X`, so it is also given by the common cokernels of the degeneracies. -/
theorem normalizedCokernel : HASpec.normalizedCokernel.{v, u} := by
  refine ⟨fun _ => HigherAlgebra.SimplexCategory.surjective_and_eq_iff_eq_σ, ?_⟩
  intro A _ _ _ _ DK N e u v
  have hu : u = fun X n => (ofQuasiInverse e X).i.f n :=
    funext₂ fun X n => (ofQuasiInverse_i_f e X n).symm
  have hv : v = fun X n => (ofQuasiInverse e X).r.f n :=
    funext₂ fun X n => (ofQuasiInverse_r_f e X n).symm
  clear_value u v
  subst hu hv
  refine ⟨fun X => (ofQuasiInverse e X).isIso_r_f_zero, fun X n => ?_,
    inclusion e, projection e, fun _ _ => rfl, fun _ _ => rfl,
    fun X => epi_of_epi_fac (ofQuasiInverse e X).retract, inclusion_projection e⟩
  exact (isCokernel_biproductDesc_iff _ _).2 ⟨(ofQuasiInverse e X).epi_r_f _,
    fun _ => (ofQuasiInverse e X).exists_r_f_comp_iff n⟩

end HABook
