module

public import HASpec.Ch01.S03.S01.I001
import HigherAlgebra.DGCategory.GradedLinearCategory
import HigherAlgebra.DGCategory.TensorProduct

public section

open HigherAlgebra

universe w v u

namespace HABook

/-- Higher Algebra, Definition 1.3.1.1, compared with tensor products and linear categories. -/
theorem dgCategory : HASpec.dgCategory.{w, v, u} := by
  intro k _ _ _ _
  refine ⟨fun M N => ⟨_, tensorMk M N, (isTensor_tensorMk M N).1, (isTensor_tensorMk M N).2⟩,
    fun C Map comp one => ⟨fun X Y Z T t ht => ?_, ?_⟩⟩
  swap
  · exact unital_and_assoc_iff_exists_linear (Map := fun X Y p => (Map X Y).X p) @comp one
  have ht : ComplexPairing.IsTensor t := ⟨ht.1, ht.2⟩
  exact ⟨ht.isLeibniz_iff_exists_hom _, fun m m' => ht.hom_ext⟩

end HABook
