module

public import HASpec.Ch01.S02.S03.I009
import HigherAlgebra.DoldKan.MooreComplex
import HigherAlgebra.Limits.KernelFamily

public section

open CategoryTheory CategoryTheory.Limits
open HigherAlgebra.DoldKan HigherAlgebra.Limits

universe v u

namespace HABook

/-- Higher Algebra, Definition 1.2.3.9. The printed description says that `N X` is a normalization
of `X`, naturally in `X`. This determines `N` up to isomorphism. -/
theorem normalizedComplex : HASpec.normalizedComplex.{v, u} := by
  intro A _ _
  have := Abelian.hasFiniteBiproducts (C := A)
  refine ⟨fun X n K j => isKernel_biproductLift_iff_mk_eq_inf _ j, fun N => ?_⟩
  refine Iff.trans ?_ (nonempty_iso_normalizedMooreComplex_iff N).symm
  constructor
  · rintro ⟨j, h0, h1, hd, hf⟩
    have h (X) := (Normalization.exists_i_f_eq_iff (j X)).2
      ⟨h0 X, fun n => (isKernel_biproductLift_iff _ _).1 (h1 X n), hd X⟩
    choose s hs using h
    refine ⟨s, fun X Y f => ?_⟩
    ext n
    exact ((congrArg _ (hs Y n)).trans (hf f n)).trans (congrArg (· ≫ _) (hs X n).symm)
  · rintro ⟨s, hs⟩
    exact ⟨fun X n => (s X).i.f n, fun X => (s X).isIso_i_f_zero,
      fun X n => (isKernel_biproductLift_iff _ _).2
        ⟨(s X).mono_i_f _, fun _ => (s X).exists_comp_i_f_iff n⟩,
      fun X => (s X).d_i_f, fun f n => HomologicalComplex.congr_hom (hs f) n⟩

end HABook
