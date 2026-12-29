module

public import HASpec.Ch01.S02.S03.I017
import HigherAlgebra.DoldKan.MooreComplex

public section

open HigherAlgebra.DoldKan.Normalization

universe v u

namespace HABook

/-- Higher Algebra, Proposition 1.2.3.17. Both descriptions of the normalized complex are
normalizations, so the inclusion and the projection are inverse homotopy equivalences. -/
theorem normalizedQuasiIso : HASpec.normalizedQuasiIso.{v, u} := by
  intro A _ _ X
  exact ⟨fun N e => ⟨(ofQuasiInverse e X).i, (ofQuasiInverse e X).r, ofQuasiInverse_i_f e X,
      ofQuasiInverse_r_f e X, quasiIso_i _, quasiIso_r _⟩,
    quasiIso_i (moore X), (moore X).r, (moore X).σ_r_f, (moore X).retract, quasiIso_r _⟩

end HABook
