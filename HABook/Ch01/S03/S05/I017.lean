module

public import HASpec.Ch01.S03.S05.I017
import HigherAlgebra.GrothendieckAbelian.TruncatedFibrantComplex

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.GrothendieckAbelian
open scoped ZeroObject

universe w v u

namespace HABook

/-- Higher Algebra, Remark 1.3.5.17. The proof takes for `M'` the truncation `τ` itself and for `s`
the identity. This is possible because the truncation of a fibrant complex at `n` is fibrant if the
homology vanishes above degree `n`. -/
theorem truncatedFibrantModel : HASpec.truncatedFibrantModel.{w, v, u} := by
  intro A _ _ _ trivialCofibrations fibrant M n hM hn
  have h : trivialCofibrations =
      MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _ := by
    ext X Y i
    exact and_congr_left' ⟨fun hi => HomologicalComplex.mono_of_mono_f i hi,
      fun (_ : Mono i) _ => inferInstance⟩
  obtain ⟨τ, t, ht, hq, hi, hτ, e, he⟩ :=
    exists_upperTruncation_rlp M n (by rwa [← h]) hn
  exact ⟨τ, τ, t, 𝟙 τ, ht, hq, inferInstance, hi, ht.1, by rwa [← h] at hτ, e,
    he.trans (Category.comp_id t).symm⟩

end HABook
