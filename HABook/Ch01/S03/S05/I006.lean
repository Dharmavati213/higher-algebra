module

public import HASpec.Ch01.S03.S05.I006
import HigherAlgebra.GrothendieckAbelian.FibrantComplex

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.GrothendieckAbelian
open scoped ZeroObject

universe w v u

namespace HABook

/-- Higher Algebra, Proposition 1.3.5.6. The argument works in every abelian category. -/
theorem fibrantComplexes : HASpec.fibrantComplexes.{w, v, u} := by
  intro A _ _ _ M trivialCofibrations fibrant
  have h : trivialCofibrations =
      MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _ := by
    ext X Y i
    exact and_congr_left' ⟨fun hi => HomologicalComplex.mono_of_mono_f i hi,
      fun (_ : Mono i) _ => inferInstance⟩
  have h' : fibrant ↔ (MorphismProperty.monomorphisms _ ⊓
      HomologicalComplex.quasiIso A (ComplexShape.down ℤ)).rlp (0 : M ⟶ 0) := by
    rw [← h]
  rw [h']
  exact ⟨fun hM n => injective_X_of_rlp hM (j := n - 1) (by simp) (by lia),
    fun hM ⟨N, hN⟩ => rlp_of_injective_X hM N hN⟩

end HABook
