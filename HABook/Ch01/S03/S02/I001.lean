module

public import HASpec.Ch01.S03.S02.I001
import HigherAlgebra.Homology.MappingComplex

public section

open HigherAlgebra HigherAlgebra.MappingComplex

universe v u

namespace HABook

/-- Higher Algebra, Definition 1.3.2.1. Chain complexes in an additive category form a differential
graded category, and regrading identifies its mapping complexes with Mathlib's cochain
complexes. -/
theorem mappingComplex : HASpec.mappingComplex.{v, u} := by
  intro A _ _ _
  exact ⟨fun M N => ⟨HigherAlgebra.mappingComplex M N, fun p => AddEquiv.refl _,
      fun p x => HigherAlgebra.mappingComplex_d_apply (sub_add_cancel p 1) x⟩,
    fun M N P p q f f' g g' n =>
      ⟨congrFun (MappingComplex.add_comp f f' g) n, congrFun (MappingComplex.comp_add f g g') n⟩,
    fun M N P p q f g i j h => entry_differential_comp f g (sub_add_cancel p 1)
      (sub_add_cancel q 1) (sub_add_cancel (p + q) 1) i j h,
    fun K M N P p q r f g h i j hij => entry_comp_assoc f g h i j hij,
    fun M N p f i j h => ⟨entry_comp_identity f i j h, entry_identity_comp f i j h⟩,
    fun M N p => ⟨toCochain_bijective (add_neg_cancel p),
      δ_toCochain (add_neg_cancel p) (add_neg_cancel (p - 1)) (sub_add_cancel p 1)⟩,
    fun M N P p q f g => toCochain_comp (add_neg_cancel p) (add_neg_cancel q)
      (add_neg_cancel (p + q)) f g⟩

end HABook
