module

public import HASpec.Ch01.S03.S02.I021
import HigherAlgebra.Homology.HomotopyClassesHomology
import HigherAlgebra.Homology.MappingComplexProjective
import HigherAlgebra.SimplicialAbelian.DiscreteMappingSpace

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.Homology HigherAlgebra.SimplicialAbelian

universe v u

namespace HABook

/-- Higher Algebra, Lemma 1.3.2.21. The complex `P` is K-projective, so `Q` may be replaced by its
truncation at degree zero. A chain map from `P` to the truncation is the same as a map on homology
in degree zero, and there are no nonzero maps of positive degree.

The recorded implementation proves that the mapping space is discrete. The isomorphism on `Ext⁰` is
`exists_homotopyClasses_addEquiv_homology`, and the vanishing of the homology of the mapping complex
in positive degrees is `exactAt_of_family_of_projective`. -/
theorem discreteMappingSpace : HASpec.discreteMappingSpace.{v, u} := by
  intro A _ _ IsMap IsTrunc DK U homotopyClasses P Q hP hP' hQ
  refine ⟨exists_homotopyClasses_addEquiv_homology 0 hP hP' hQ, fun C e T i hC hT => ?_⟩
  have he (p : ℤ) (x : C.X p) := funext (hC p x)
  refine ⟨fun p hp => (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (exactAt_of_family_of_projective e he 0 hP hP' hQ p hp), ?_⟩
  obtain ⟨q, hq, hq'⟩ := exists_rlp_mappingSpace_homology e he 0 hP hP' hQ
    ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2⟩
  exact ⟨q, fun x f hf => hq x f (funext hf), hq'⟩

end HABook
