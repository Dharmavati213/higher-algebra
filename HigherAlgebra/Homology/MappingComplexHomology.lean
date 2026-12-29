module

public import HigherAlgebra.Homology.MappingComplex
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Homology of the mapping complex

Let `X` and `Y` be chain complexes indexed by the integers in a preadditive category. The complex
`signedShift Y n ε` has `Y.X (i + n)` in degree `i` and the differential of `Y` multiplied by `ε`.
For `ε = (-1) ^ n`, the cycles of degree `n` in `mappingComplex X Y` are the chain maps from `X` to
this complex, and a cycle is a boundary exactly when its chain map is homotopic to zero. So the
homology group of degree `n` is the group of homotopy classes of chain maps.

The result is stated for any complex with an isomorphism to the mapping complex. The complexes
`signedShift Y n ε` for the two values of `ε` are isomorphic.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HigherAlgebra

open MappingComplex

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The chain complex with `Y.X (i + n)` in degree `i` and the differential of `Y` multiplied by
the sign `ε`. -/
def signedShift (Y : ChainComplex A ℤ) (n : ℤ) (ε : ℤˣ) : ChainComplex A ℤ where
  X i := Y.X (i + n)
  d i j := ε • Y.d (i + n) (j + n)
  shape i j h := by
    rw [Y.shape _ _ (fun h' => h (by simp only [ComplexShape.down_Rel] at h' ⊢; lia)), smul_zero]
  d_comp_d' i j k _ _ := by simp

/-- The shifted complex with the sign `(-1) ^ n` is isomorphic to the one without sign, by the
sign `(-1) ^ (i * n)` in degree `i`. -/
def signedShiftIso (Y : ChainComplex A ℤ) (n : ℤ) :
    signedShift Y n n.negOnePow ≅ signedShift Y n 1 :=
  have h (i : ℤ) : ((i * n).negOnePow • 𝟙 (Y.X (i + n))) ≫ ((i * n).negOnePow • 𝟙 (Y.X (i + n))) =
      𝟙 (Y.X (i + n)) := by
    simp [Linear.comp_units_smul, smul_smul]
  HomologicalComplex.Hom.isoOfComponents
    (fun i => ⟨(i * n).negOnePow • 𝟙 (Y.X (i + n)), (i * n).negOnePow • 𝟙 (Y.X (i + n)), h i, h i⟩)
    fun i j hij => by
      obtain rfl : i = j + 1 := by simpa using hij.symm
      change (((j + 1) * n).negOnePow • 𝟙 (Y.X (j + 1 + n))) ≫
          ((1 : ℤˣ) • Y.d (j + 1 + n) (j + n)) =
        (n.negOnePow • Y.d (j + 1 + n) (j + n)) ≫ ((j * n).negOnePow • 𝟙 (Y.X (j + n)))
      simp [add_mul, Int.negOnePow_add, smul_smul, Linear.comp_units_smul]

@[simp]
theorem signedShiftIso_hom_f (Y : ChainComplex A ℤ) (n i : ℤ) :
    (signedShiftIso Y n).hom.f i = (i * n).negOnePow • 𝟙 (Y.X (i + n)) := rfl

namespace MappingComplex

variable {X Y : ChainComplex A ℤ} {m n : ℤ}

/-- A family of degree `n` is a cycle exactly when it commutes with the differentials of `X` and
of the shift of `Y` with the sign `(-1) ^ n`. -/
theorem differential_eq_zero_iff (h : m + 1 = n) (x : Family X Y n) :
    differential h x = 0 ↔ ∀ i j : ℤ, j + 1 = i →
      x i ≫ (n.negOnePow • Y.d (i + n) (j + n)) = X.d i j ≫ x j := by
  have key (i j k : ℤ) (hij : j + 1 = i) (hk : k = j + n) :
      entry (differential h x) i k (by lia) =
        n.negOnePow • (x i ≫ (n.negOnePow • Y.d (i + n) (j + n)) - X.d i j ≫ x j) ≫
          (Y.XIsoOfEq hk.symm).hom := by
    subst hk
    rw [entry_differential h x i (j + n) (i + n) j _ rfl (by lia), entry_rfl, entry_rfl]
    simp [smul_sub, Linear.comp_units_smul, smul_smul]
  constructor
  · intro H i j hij
    have := key i j _ hij rfl
    rw [H, entry_zero] at this
    simpa [sub_eq_zero, smul_eq_zero_iff_eq] using this.symm
  · intro H
    refine family_ext fun i j hij => ?_
    rw [key i (i - 1) j (by lia) (by lia), H i (i - 1) (by lia)]
    simp

/-- The chain map to the shifted complex given by a cycle of degree `n`. -/
def homOfCycle (h : m + 1 = n) (x : Family X Y n) (hx : differential h x = 0) :
    X ⟶ signedShift Y n n.negOnePow where
  f := x
  comm' i j hij := (differential_eq_zero_iff h x).1 hx i j hij

/-- A chain map to the shifted complex is homotopic to zero exactly when its components form a
boundary. -/
theorem nonempty_homotopy_zero_iff (f : X ⟶ signedShift Y n n.negOnePow) :
    Nonempty (Homotopy f 0) ↔ ∃ y : Family X Y (n + 1), differential rfl y = f.f := by
  have hd (y : Family X Y (n + 1)) (i : ℤ) : differential rfl y i =
      entry y i (i + 1 + n) (by lia) ≫ Y.d (i + 1 + n) (i + n) +
        n.negOnePow • X.d i (i - 1) ≫ entry y (i - 1) (i + n) (by lia) := by
    rw [← entry_rfl (differential rfl y),
      entry_differential rfl y i (i + n) (i + 1 + n) (i - 1) _ (by lia) rfl, Int.negOnePow_succ,
      Units.neg_smul, sub_neg_eq_add]
  constructor
  · rintro ⟨H⟩
    let t (i j : ℤ) : X.X i ⟶ Y.X (j + n) := H.hom i j
    let y : Family X Y (n + 1) := fun i => n.negOnePow • (t i (i + 1) ≫
      (Y.XIsoOfEq (show i + 1 + n = i + (n + 1) by lia)).hom)
    have hy (k l : ℤ) (h : k + 1 = l) :
        entry y k (l + n) (by lia) = n.negOnePow • t k l := by
      subst h
      simp [entry, y, Linear.units_smul_comp]
    refine ⟨y, funext fun i => ?_⟩
    have hc := H.comm i
    rw [dNext_eq H.hom (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq H.hom (show (ComplexShape.down ℤ).Rel (i + 1) i by simp),
      HomologicalComplex.zero_f, add_zero] at hc
    refine Eq.trans ?_ hc.symm
    change _ = X.d i (i - 1) ≫ t (i - 1) i +
      t i (i + 1) ≫ (n.negOnePow • Y.d (i + 1 + n) (i + n))
    rw [hd, hy i (i + 1) rfl, hy (i - 1) i (by lia)]
    simp only [Linear.comp_units_smul, Linear.units_smul_comp, smul_smul, Int.units_mul_self,
      one_smul]
    exact add_comm _ _
  · rintro ⟨y, hy⟩
    let t (i j : ℤ) (h : j = i + 1) : X.X i ⟶ Y.X (j + n) :=
      n.negOnePow • entry y i (j + n) (by lia)
    let h (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
        X.X i ⟶ (signedShift Y n n.negOnePow).X j := t i j (by simpa using hij.symm)
    have : f = Homotopy.nullHomotopicMap' h := by
      ext i
      rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)
        (show (ComplexShape.down ℤ).Rel i (i - 1) by simp)]
      refine (congrFun hy i).symm.trans ?_
      change _ = X.d i (i - 1) ≫ t (i - 1) i (by lia) +
        t i (i + 1) rfl ≫ (n.negOnePow • Y.d (i + 1 + n) (i + n))
      simp only [hd, t]
      rw [Linear.comp_units_smul, Linear.comp_units_smul, Linear.units_smul_comp, smul_smul,
        Int.units_mul_self, one_smul]
      exact add_comm _ _
    rw [this]
    exact ⟨Homotopy.nullHomotopy' h⟩

end MappingComplex

section Homology

variable (C : ChainComplex AddCommGrpCat.{v} ℤ) (n : ℤ)

/-- The cycles of a chain complex of abelian groups form a subgroup of its terms. -/
private theorem iCycles_injective : Function.Injective (C.iCycles n) :=
  (AddCommGrpCat.mono_iff_injective _).1 inferInstance

/-- An element is a cycle when its differential is zero. -/
private theorem exists_iCycles_eq (x : C.X n) (hx : C.d n (n - 1) x = 0) :
    ∃ z : C.cycles n, C.iCycles n z = x :=
  (ShortComplex.ab_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (C.iCycles n) (C.d n (n - 1)) (C.iCycles_d n (n - 1)))
    (C.cyclesIsKernel n (n - 1) (by simp))) x hx

/-- The class of a cycle is zero exactly when the cycle is a boundary. -/
private theorem homologyπ_eq_zero_iff (z : C.cycles n) :
    C.homologyπ n z = 0 ↔ ∃ y, C.d (n + 1) n y = C.iCycles n z := by
  have hi (y) : C.iCycles n (C.toCycles (n + 1) n y) = C.d (n + 1) n y :=
    ConcreteCategory.congr_hom (C.toCycles_i (n + 1) n) y
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := (ShortComplex.ab_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk (C.toCycles (n + 1) n) (C.homologyπ n) (C.toCycles_comp_homologyπ _ _))
      (C.homologyIsCokernel (n + 1) n (by simp))) z h
    exact ⟨y, (hi y).symm⟩
  · rintro ⟨y, hy⟩
    obtain rfl : C.toCycles (n + 1) n y = z := iCycles_injective C n ((hi y).trans hy)
    exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (n + 1) n) y

end Homology

/-- Let `C` be isomorphic to the mapping complex of `X` and `Y`. The cycles of degree `n` in `C`
are the chain maps from `X` to the shift of `Y` with the sign `(-1) ^ n`, with the same
components. The homology of `C` in degree `n` is the group of homotopy classes of these maps, and
the class of a cycle goes to the class of its chain map. -/
theorem exists_mappingComplex_homology_addEquiv {X Y : ChainComplex A ℤ}
    {C : ChainComplex AddCommGrpCat.{v} ℤ} (α : C ≅ mappingComplex X Y) (n : ℤ) :
    ∃ (ψ : C.cycles n ≃+ (X ⟶ signedShift Y n n.negOnePow))
      (φ : C.homology n ≃+ ((HomotopyCategory.quotient A (ComplexShape.down ℤ)).obj X ⟶
        (HomotopyCategory.quotient A (ComplexShape.down ℤ)).obj (signedShift Y n n.negOnePow))),
      (∀ (z : C.cycles n) (i : ℤ), (ψ z).f i = (α.hom.f n (C.iCycles n z) : Family X Y n) i) ∧
      ∀ z : C.cycles n, φ (C.homologyπ n z) =
        (HomotopyCategory.quotient A (ComplexShape.down ℤ)).map (ψ z) := by
  let Q := HomotopyCategory.quotient A (ComplexShape.down ℤ)
  let e (p : ℤ) : C.X p ≃+ Family X Y p :=
    ((HomologicalComplex.eval _ _ p).mapIso α).addCommGroupIsoToAddEquiv
  have he {p q : ℤ} (h : q + 1 = p) (x : C.X p) : e q (C.d p q x) = differential h (e p x) :=
    (ConcreteCategory.congr_hom (α.hom.comm p q) x).symm.trans (mappingComplex_d_apply h _)
  have hz (z : C.cycles n) : differential (sub_add_cancel n 1) (e n (C.iCycles n z)) = 0 := by
    rw [← he]
    exact (congrArg (e (n - 1)) (ConcreteCategory.congr_hom (C.iCycles_d n (n - 1)) z)).trans
      (map_zero _)
  let i : C.cycles n →+ Family X Y n := (e n).toAddMonoidHom.comp (C.iCycles n).hom
  let ψ₀ : C.cycles n →+ (X ⟶ signedShift Y n n.negOnePow) :=
    { toFun := fun z => homOfCycle _ _ (hz z)
      map_zero' := by
        ext k
        exact congrFun (map_zero i) k
      map_add' := fun z w => by
        ext k
        exact congrFun (map_add i z w) k }
  have hψ : Function.Bijective ψ₀ := by
    constructor
    · intro z w H
      refine iCycles_injective C n ((e n).injective (funext fun k => ?_))
      exact congrArg (fun g => g.f k) H
    · intro g
      obtain ⟨x, hx⟩ := (e n).surjective g.f
      obtain ⟨z, hz⟩ := exists_iCycles_eq C n x <| (e (n - 1)).injective <| by
        rw [he (sub_add_cancel n 1), hx, map_zero]
        exact (differential_eq_zero_iff _ _).2 fun i j h => g.comm i j
      refine ⟨z, ?_⟩
      ext k
      exact congrFun ((congrArg (e n) hz).trans hx) k
  let a : C.cycles n →+ C.homology n := (C.homologyπ n).hom
  let b : C.cycles n →+ (Q.obj X ⟶ Q.obj (signedShift Y n n.negOnePow)) := Q.mapAddHom.comp ψ₀
  have ha : Function.Surjective a := (AddCommGrpCat.epi_iff_surjective _).1
    (inferInstanceAs (Epi (C.homologyπ n)))
  have hb : Function.Surjective b := Q.map_surjective.comp hψ.2
  have hker : a.ker = b.ker := by
    ext z
    refine (homologyπ_eq_zero_iff C n z).trans (Iff.trans ?_
      ((nonempty_homotopy_zero_iff (ψ₀ z)).symm.trans
        (HomotopyCategory.quotient_map_eq_zero_iff _).symm))
    refine (e (n + 1)).toEquiv.exists_congr fun y => ?_
    exact (e n).injective.eq_iff.symm.trans (iff_of_eq (congrArg (· = _) (he rfl y)))
  let φ : C.homology n ≃+ (Q.obj X ⟶ Q.obj (signedShift Y n n.negOnePow)) :=
    (QuotientAddGroup.quotientKerEquivOfSurjective a ha).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective b hb))
  refine ⟨AddEquiv.ofBijective ψ₀ hψ, φ, fun z i => rfl, fun z => ?_⟩
  have : (QuotientAddGroup.quotientKerEquivOfSurjective a ha).symm (a z) =
      (z : C.cycles n ⧸ a.ker) := (AddEquiv.symm_apply_eq _).2 rfl
  change φ (a z) = b z
  simp only [φ, AddEquiv.trans_apply, this]
  rfl

end HigherAlgebra
