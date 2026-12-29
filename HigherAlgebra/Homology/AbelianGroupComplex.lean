module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Quasi-isomorphisms of complexes of abelian groups, by elements

A map of complexes of abelian groups is an isomorphism on homology in some degree when two
conditions on elements hold. First, a cycle whose image is a boundary is itself a boundary.
Second, every cycle of the target differs by a boundary from the image of a cycle. The first
condition gives injectivity on homology and the second one gives surjectivity.
-/

public section

open CategoryTheory

universe v

namespace HigherAlgebra.Homology

section ShortComplex

variable (S : ShortComplex AddCommGrpCat.{v})

private theorem iCycles_injective : Function.Injective S.iCycles :=
  (AddCommGrpCat.mono_iff_injective _).1 inferInstance

private theorem g_iCycles (z : S.cycles) : S.g (S.iCycles z) = 0 :=
  ConcreteCategory.congr_hom S.iCycles_g z

private theorem iCycles_toCycles (y : S.X₁) : S.iCycles (S.toCycles y) = S.f y :=
  ConcreteCategory.congr_hom S.toCycles_i y

private theorem exists_iCycles_eq (x : S.X₂) (hx : S.g x = 0) : ∃ z : S.cycles, S.iCycles z = x :=
  (ShortComplex.ab_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk S.iCycles S.g S.iCycles_g) S.cyclesIsKernel) x hx

private theorem homologyπ_surjective : Function.Surjective S.homologyπ :=
  (AddCommGrpCat.epi_iff_surjective _).1 inferInstance

/-- The class of a cycle is zero exactly when the cycle is a boundary. -/
private theorem homologyπ_eq_zero_iff (z : S.cycles) :
    S.homologyπ z = 0 ↔ ∃ y : S.X₁, S.f y = S.iCycles z := by
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ) S.homologyIsCokernel) z hz
    exact ⟨y, (iCycles_toCycles S y).symm.trans (congrArg S.iCycles hy)⟩
  · rintro ⟨y, hy⟩
    rw [← iCycles_injective S ((iCycles_toCycles S y).trans hy)]
    exact ConcreteCategory.congr_hom S.toCycles_comp_homologyπ y

variable {S}

private theorem quasiIso_of_forall_exists {T : ShortComplex AddCommGrpCat.{v}} (φ : S ⟶ T)
    (inj : ∀ x : S.X₂, S.g x = 0 → ∀ y : T.X₁, T.f y = φ.τ₂ x → ∃ z : S.X₁, S.f z = x)
    (surj : ∀ y : T.X₂, T.g y = 0 → ∃ x : S.X₂, S.g x = 0 ∧ ∃ w : T.X₁, φ.τ₂ x = y + T.f w) :
    ShortComplex.QuasiIso φ := by
  have hi (z : S.cycles) : T.iCycles (ShortComplex.cyclesMap φ z) = φ.τ₂ (S.iCycles z) :=
    ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) z
  have hπ (z : S.cycles) : ShortComplex.homologyMap φ (S.homologyπ z) =
      T.homologyπ (ShortComplex.cyclesMap φ z) :=
    ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ) z
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨z, rfl⟩ := homologyπ_surjective S a
    rw [hπ, homologyπ_eq_zero_iff] at ha
    obtain ⟨y, hy⟩ := ha
    exact (homologyπ_eq_zero_iff S z).2 (inj _ (g_iCycles S z) y (hy.trans (hi z)))
  · intro b
    obtain ⟨z, rfl⟩ := homologyπ_surjective T b
    obtain ⟨x, hx, t, ht⟩ := surj _ (g_iCycles T z)
    obtain ⟨x, rfl⟩ := exists_iCycles_eq S x hx
    refine ⟨S.homologyπ x, ?_⟩
    rw [hπ, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff]
    exact ⟨t, by rw [map_sub, hi, ht, add_sub_cancel_left]⟩

end ShortComplex

variable {ι : Type*} {c : ComplexShape ι} {C D : HomologicalComplex AddCommGrpCat.{v} c}

/-- A complex of abelian groups is exact at `j` when every cycle is a boundary. Here `i` and `k`
are the indices before and after `j`. -/
theorem exactAt_of_forall_exists (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (h : ∀ x : C.X j, C.d j k x = 0 → ∃ y : C.X i, C.d i j y = x) : C.ExactAt j := by
  rw [C.exactAt_iff' i j k hi hk, ShortComplex.ab_exact_iff]
  exact h

/-- A map `θ : C ⟶ D` of complexes of abelian groups is a quasi-isomorphism at `j` when a cycle of
`C` is a boundary if its image is one, and every cycle of `D` is the image of a cycle up to a
boundary. Here `i` and `k` are the indices before and after `j`. -/
theorem quasiIsoAt_of_forall_exists (θ : C ⟶ D) (i j k : ι) (hi : c.prev j = i)
    (hk : c.next j = k)
    (inj : ∀ x : C.X j, C.d j k x = 0 → ∀ y : D.X i, D.d i j y = θ.f j x →
      ∃ z : C.X i, C.d i j z = x)
    (surj : ∀ y : D.X j, D.d j k y = 0 → ∃ x : C.X j, C.d j k x = 0 ∧
      ∃ w : D.X i, θ.f j x = y + D.d i j w) : QuasiIsoAt θ j := by
  rw [quasiIsoAt_iff' θ i j k hi hk]
  exact quasiIso_of_forall_exists _ inj surj

end HigherAlgebra.Homology
