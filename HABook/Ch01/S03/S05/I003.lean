module

public import HASpec.Ch01.S03.S05.I003
import HigherAlgebra.GrothendieckAbelian.InjectiveModelStructure

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe w v u

namespace HABook

/-- Higher Algebra, Proposition 1.3.5.3: the injective model structure on chain complexes. -/
theorem injectiveModelStructure : HASpec.injectiveModelStructure.{w, v, u} := by
  intro A _ _ _
  obtain ⟨M, hc, hw, hf, hproper, hcomb⟩ :=
    HigherAlgebra.GrothendieckAbelian.exists_injectiveModelStructure.{w} A
      (c := ComplexShape.down ℤ) (fun j => ⟨j + 1, by simp⟩)
  have mono_iff {K L : ChainComplex A ℤ} (f : K ⟶ L) : Mono f ↔ ∀ k : ℤ, Mono (f.f k) :=
    ⟨fun _ _ => inferInstance, fun h => HomologicalComplex.mono_of_mono_f f h⟩
  refine ⟨M, fun K L f => ?_, fun K L f => ?_, fun K L f => ?_, hproper, hcomb⟩
  · rw [cofibration_iff, hc]
    exact mono_iff f
  · rw [weakEquivalence_iff, hw]
    rfl
  · rw [fibration_iff, hf]
    exact ⟨fun h X Y i hi hi' => h i ⟨(mono_iff i).2 hi, hi'⟩,
      fun h X Y i hi => h i ((mono_iff i).1 hi.1) hi.2⟩

end HABook
