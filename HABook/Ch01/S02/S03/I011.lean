module

public import HASpec.Ch01.S02.S03.I011
import HigherAlgebra.DoldKan.IdentitySummand
import HigherAlgebra.SimplexCategory.Surjections

public section

open HigherAlgebra.DoldKan HigherAlgebra.SimplexCategory

universe v u

namespace HABook

/-- Higher Algebra, Remark 1.2.3.11. The normalized complex of the Dold–Kan construction of a
complex is the complex itself. -/
theorem doldKanUnit : HASpec.doldKanUnit.{v, u} := by
  refine ⟨fun α hα hk => ?_, fun A _ _ => ⟨fun K n => ⟨mono_inj_id K n, mk_inj_id_eq_objX K n⟩,
    inj_id_comp_δ_zero, existsUnique_normalizedMooreComplexΓ₀Iso A⟩⟩
  obtain ⟨i, hi⟩ := exists_surjective_δ_succ_comp α hα hk
  exact ⟨i.succ, i.succ_ne_zero, _, injective_and_notMem_range_iff_eq_δ i.succ, hi⟩

end HABook
