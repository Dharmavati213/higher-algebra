module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Common kernels and cokernels of finite families

A kernel of the map to a biproduct with components `f i` represents the maps that are killed by
every `f i`. It is also the intersection of the kernels of the `f i`. Dually, a cokernel of the map
from a biproduct with components `f i` represents the maps that kill every `f i`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HigherAlgebra.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {ι : Type*}

section Kernel

variable {X : C} {Y : ι → C} [HasBiproduct Y] (f : ∀ i, X ⟶ Y i)

/-- A map is killed by a map to a biproduct exactly when it is killed by all components. -/
theorem comp_biproductLift_eq_zero_iff {K : C} (j : K ⟶ X) :
    j ≫ biproduct.lift f = 0 ↔ ∀ i, j ≫ f i = 0 := by
  constructor
  · intro h i
    simpa using h =≫ biproduct.π _ i
  · intro h
    ext i
    simpa using h i

/-- A map `j` is a kernel of the map with components `f i` exactly when it is a monomorphism and
the maps that factor through `j` are those killed by every `f i`. -/
theorem isKernel_biproductLift_iff {K : C} (j : K ⟶ X) :
    (∃ w : j ≫ biproduct.lift f = 0, Nonempty (IsLimit (KernelFork.ofι j w))) ↔
      Mono j ∧ ∀ (Z : C) (φ : Z ⟶ X), (∃ g : Z ⟶ K, g ≫ j = φ) ↔ ∀ i, φ ≫ f i = 0 := by
  constructor
  · rintro ⟨w, ⟨h⟩⟩
    refine ⟨mono_of_isLimit_fork h, fun Z φ => ⟨?_, fun hφ => ?_⟩⟩
    · rintro ⟨g, rfl⟩ i
      rw [Category.assoc, (comp_biproductLift_eq_zero_iff f j).1 w i, comp_zero]
    · have l := KernelFork.IsLimit.lift' h φ ((comp_biproductLift_eq_zero_iff f φ).2 hφ)
      exact ⟨l.1, l.2⟩
  · rintro ⟨hj, h⟩
    refine ⟨(comp_biproductLift_eq_zero_iff f j).2 ((h K j).1 ⟨𝟙 _, Category.id_comp _⟩),
      ⟨KernelFork.IsLimit.ofι' _ _ fun φ hφ => ?_⟩⟩
    have hg := (h _ φ).2 ((comp_biproductLift_eq_zero_iff f φ).1 hφ)
    exact ⟨hg.choose, hg.choose_spec⟩

/-- A map `j` is a kernel of the map with components `f i` exactly when it is a monomorphism that
represents the intersection of the kernels of the `f i`. -/
theorem isKernel_biproductLift_iff_mk_eq_inf [Fintype ι] [HasKernels C] [HasPullbacks C]
    {K : C} (j : K ⟶ X) :
    (∃ w : j ≫ biproduct.lift f = 0, Nonempty (IsLimit (KernelFork.ofι j w))) ↔
      ∃ _ : Mono j, Subobject.mk j = Finset.univ.inf fun i => kernelSubobject (f i) := by
  have hf {Z : C} (φ : Z ⟶ X) :
      (Finset.univ.inf fun i => kernelSubobject (f i)).Factors φ ↔ ∀ i, φ ≫ f i = 0 := by
    simp only [Subobject.finset_inf_factors, Finset.mem_univ, true_imp_iff,
      kernelSubobject_factors_iff]
  rw [isKernel_biproductLift_iff, ← exists_prop]
  refine exists_congr fun hj => ⟨fun h => le_antisymm ?_ ?_, ?_⟩
  · have hj' := (hf j).2 ((h K j).1 ⟨𝟙 _, Category.id_comp _⟩)
    exact Subobject.mk_le_of_comm (Subobject.factorThru _ j hj') (by simp)
  · obtain ⟨g, hg⟩ := (h _ _).2 ((hf _).1 (Subobject.factors_self _))
    exact Subobject.le_mk_of_comm g hg
  · intro h Z φ
    rw [← hf, ← h]
    exact (Subobject.mk_factors_iff _ _).symm

end Kernel

section Cokernel

variable {X : ι → C} {Y : C} [HasBiproduct X] (f : ∀ i, X i ⟶ Y)

/-- A map kills a map from a biproduct exactly when it kills all components. -/
theorem biproductDesc_comp_eq_zero_iff {Q : C} (p : Y ⟶ Q) :
    biproduct.desc f ≫ p = 0 ↔ ∀ i, f i ≫ p = 0 := by
  constructor
  · intro h i
    simpa using biproduct.ι _ i ≫= h
  · intro h
    ext i
    simpa using h i

/-- A map `p` is a cokernel of the map with components `f i` exactly when it is an epimorphism and
the maps that factor through `p` are those that kill every `f i`. -/
theorem isCokernel_biproductDesc_iff {Q : C} (p : Y ⟶ Q) :
    (∃ w : biproduct.desc f ≫ p = 0, Nonempty (IsColimit (CokernelCofork.ofπ p w))) ↔
      Epi p ∧ ∀ (Z : C) (φ : Y ⟶ Z), (∃ g : Q ⟶ Z, p ≫ g = φ) ↔ ∀ i, f i ≫ φ = 0 := by
  constructor
  · rintro ⟨w, ⟨h⟩⟩
    refine ⟨epi_of_isColimit_cofork h, fun Z φ => ⟨?_, fun hφ => ?_⟩⟩
    · rintro ⟨g, rfl⟩ i
      rw [← Category.assoc, (biproductDesc_comp_eq_zero_iff f p).1 w i, zero_comp]
    · have l := CokernelCofork.IsColimit.desc' h φ ((biproductDesc_comp_eq_zero_iff f φ).2 hφ)
      exact ⟨l.1, l.2⟩
  · rintro ⟨hp, h⟩
    refine ⟨(biproductDesc_comp_eq_zero_iff f p).2 ((h Q p).1 ⟨𝟙 _, Category.comp_id _⟩),
      ⟨CokernelCofork.IsColimit.ofπ' _ _ fun φ hφ => ?_⟩⟩
    have hg := (h _ φ).2 ((biproductDesc_comp_eq_zero_iff f φ).1 hφ)
    exact ⟨hg.choose, hg.choose_spec⟩

end Cokernel

end HigherAlgebra.Limits
