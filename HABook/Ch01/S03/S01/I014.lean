module

public import HASpec.Ch01.S03.S01.I014
import HigherAlgebra.SimplicialAbelian.FibrantSimplicialCategory

public section

universe w v u

namespace HABook

/-- Higher Algebra, Remark 1.3.1.14. The underlying simplicial category of a differential graded
category is fibrant. -/
theorem dgUnderlyingSimplicialCategoryFibrant :
    HASpec.dgUnderlyingSimplicialCategoryFibrant.{w, v, u} := by
  intro k _ C Map comp one _ _ _ T i _ _ θ _ _ _ _
  exact HigherAlgebra.SimplicialAbelian.isFibrantSimplicialCategory_of_iso_forget θ

end HABook
