module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Full faithfulness of t-exact functors on bounded objects

Let `D` and `E` be triangulated categories with t-structures, and let `F` be a functor from
`D` to `E` that is t-exact and maps the first two maps of a distinguished triangle to the first
two maps of a distinguished triangle. Let `P` be a class of connective objects of `D`, called cells,
such that every object of `D` that is bounded on the right has a cell of lowest degree whose cofiber
has a better bound.

If `F` is bijective on the maps from the shifts of a cell to the shifts of an object of the heart,
then `F` is bijective on the maps from `X` to `Y` for all `X` bounded on the right and all `Y`
bounded on the left. We use the five lemma for the cells of `X` and for the truncations of `Y`. Maps
from `X` to `Y` are zero if the bounds are far enough apart, so an induction on the distance of
the bounds is enough.

The functor `F` need not come with a natural isomorphism to the shifts. So we use the four short
statements of the five lemma that do not need the third map of a triangle.

## Main results

* `HigherAlgebra.Triangulated.additive_of_exists_distTriang`
* `HigherAlgebra.Triangulated.bijective_map_of_isLE_of_isGE`
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated
open scoped ZeroObject

namespace HigherAlgebra.Triangulated

/-- Whether a functor is bijective on the maps from `X` to `Y` depends only on the isomorphism
classes of `X` and `Y`. -/
theorem bijective_map_of_iso {D E : Type*} [Category* D] [Category* E] (F : D ⥤ E) {X X' Y Y' : D}
    (e : X ≅ X') (e' : Y ≅ Y') (h : Function.Bijective (F.map : (X ⟶ Y) → _)) :
    Function.Bijective (F.map : (X' ⟶ Y') → _) := by
  convert ((F.mapIso e).homCongr (F.mapIso e')).bijective.comp
    (h.comp (e.homCongr e').symm.bijective) using 1
  ext φ
  rw [Function.comp_apply, Function.comp_apply, ← F.map_homCongr, Equiv.apply_symm_apply]

section FiveLemma

variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E]

/-- The two maps are exact for the maps to every object and for the maps from every object. -/
private structure IsExactPair {X Y Z : D} (u : X ⟶ Y) (v : Y ⟶ Z) : Prop where
  comp_eq_zero : u ≫ v = 0
  exists_comp ⦃T : D⦄ (f : Y ⟶ T) (hf : u ≫ f = 0) : ∃ g, f = v ≫ g
  exists_eq_comp ⦃T : D⦄ (f : T ⟶ Y) (hf : f ≫ v = 0) : ∃ g, f = g ≫ u

variable {F : D ⥤ E} [F.Additive] {C' A B C A' X Y : D} {k : C' ⟶ A} {f : A ⟶ B} {g : B ⟶ C}
  {h : C ⟶ A'}

private theorem injective_from (h₁ : IsExactPair f g) (h₂ : IsExactPair g h)
    (h₂' : IsExactPair (F.map g) (F.map h)) (hA : ∀ φ : A ⟶ Y, F.map φ = 0 → φ = 0)
    (hC : ∀ φ : C ⟶ Y, F.map φ = 0 → φ = 0)
    (hA' : Function.Surjective (F.map : (A' ⟶ Y) → _)) (φ : B ⟶ Y) (hφ : F.map φ = 0) :
    φ = 0 := by
  obtain ⟨ψ, rfl⟩ := h₁.exists_comp φ (hA _ (by rw [F.map_comp, hφ, comp_zero]))
  obtain ⟨χ, hχ⟩ := h₂'.exists_comp (F.map ψ) (by rw [← F.map_comp, hφ])
  obtain ⟨χ, rfl⟩ := hA' χ
  obtain rfl : ψ = h ≫ χ := by
    rw [← sub_eq_zero]
    exact hC _ (by rw [F.map_sub, F.map_comp, hχ, sub_self])
  rw [← Category.assoc, h₂.comp_eq_zero, zero_comp]

private theorem surjective_from (h₀ : IsExactPair k f)
    (h₁' : IsExactPair (F.map f) (F.map g)) (hA : Function.Surjective (F.map : (A ⟶ Y) → _))
    (hC : Function.Surjective (F.map : (C ⟶ Y) → _))
    (hC' : ∀ φ : C' ⟶ Y, F.map φ = 0 → φ = 0) :
    Function.Surjective (F.map : (B ⟶ Y) → _) := by
  intro φ
  obtain ⟨a, ha⟩ := hA (F.map f ≫ φ)
  obtain ⟨b, rfl⟩ := h₀.exists_comp a (hC' _ (by
    rw [F.map_comp, ha, ← Category.assoc, ← F.map_comp, h₀.comp_eq_zero, F.map_zero, zero_comp]))
  obtain ⟨c, hc⟩ := h₁'.exists_comp (φ - F.map b)
    (by rw [Preadditive.comp_sub, ← ha, F.map_comp, sub_self])
  obtain ⟨c, rfl⟩ := hC c
  exact ⟨b + g ≫ c, by rw [F.map_add, F.map_comp, ← hc, add_sub_cancel]⟩

private theorem injective_to (h₀ : IsExactPair k f) (h₀' : IsExactPair (F.map k) (F.map f))
    (h₁ : IsExactPair f g) (hA : ∀ φ : X ⟶ A, F.map φ = 0 → φ = 0)
    (hC : ∀ φ : X ⟶ C, F.map φ = 0 → φ = 0)
    (hC' : Function.Surjective (F.map : (X ⟶ C') → _)) (φ : X ⟶ B) (hφ : F.map φ = 0) :
    φ = 0 := by
  obtain ⟨ψ, rfl⟩ := h₁.exists_eq_comp φ (hC _ (by rw [F.map_comp, hφ, zero_comp]))
  obtain ⟨χ, hχ⟩ := h₀'.exists_eq_comp (F.map ψ) (by rw [← F.map_comp, hφ])
  obtain ⟨χ, rfl⟩ := hC' χ
  obtain rfl : ψ = χ ≫ k := by
    rw [← sub_eq_zero]
    exact hA _ (by rw [F.map_sub, F.map_comp, hχ, sub_self])
  rw [Category.assoc, h₀.comp_eq_zero, comp_zero]

private theorem surjective_to (h₁' : IsExactPair (F.map f) (F.map g))
    (h₂ : IsExactPair g h) (hA : Function.Surjective (F.map : (X ⟶ A) → _))
    (hC : Function.Surjective (F.map : (X ⟶ C) → _))
    (hA' : ∀ φ : X ⟶ A', F.map φ = 0 → φ = 0) :
    Function.Surjective (F.map : (X ⟶ B) → _) := by
  intro φ
  obtain ⟨c, hc⟩ := hC (φ ≫ F.map g)
  obtain ⟨b, rfl⟩ := h₂.exists_eq_comp c (hA' _ (by
    rw [F.map_comp, hc, Category.assoc, ← F.map_comp, h₂.comp_eq_zero, F.map_zero, comp_zero]))
  obtain ⟨a, ha⟩ := h₁'.exists_eq_comp (φ - F.map b)
    (by rw [Preadditive.sub_comp, ← hc, F.map_comp, sub_self])
  obtain ⟨a, rfl⟩ := hA a
  exact ⟨b + a ≫ f, by rw [F.map_add, F.map_comp, ← ha, add_sub_cancel]⟩

end FiveLemma

variable {D E : Type*} [Category* D] [Category* E] [HasZeroObject D] [HasZeroObject E]
  [HasShift D ℤ] [HasShift E ℤ] [Preadditive D] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated D] [Pretriangulated E]

private theorem isExactPair_of_distTriang {T : Triangle D} (hT : T ∈ distTriang D) :
    IsExactPair T.mor₁ T.mor₂ :=
  ⟨comp_distTriang_mor_zero₁₂ T hT, fun _ f ↦ Triangle.yoneda_exact₂ T hT f,
    fun _ f ↦ Triangle.coyoneda_exact₂ T hT f⟩


variable {F : D ⥤ E} {t : TStructure D} {t' : TStructure E} (P : ObjectProperty D)
  (hF : ∀ T ∈ distTriang D, ∃ δ, Triangle.mk (F.map T.mor₁) (F.map T.mor₂) δ ∈ distTriang E)
  (hle : ∀ X n, t.IsLE X n → t'.IsLE (F.obj X) n) (hge : ∀ X n, t.IsGE X n → t'.IsGE (F.obj X) n)

include hF in
private theorem isExactPair_map {T : Triangle D} (hT : T ∈ distTriang D) :
    IsExactPair (F.map T.mor₁) (F.map T.mor₂) :=
  (hF T hT).elim fun _ h ↦ isExactPair_of_distTriang h

include hF in
/-- A functor that maps the first two maps of a distinguished triangle to the first two maps of a
distinguished triangle is additive. -/
theorem additive_of_exists_distTriang : F.Additive := by
  have h₀ (X Y : D) : F.map (0 : X ⟶ Y) = 0 := by
    have h : F.map (𝟙 X) ≫ F.map (0 : X ⟶ 0) = 0 :=
      (isExactPair_map hF (contractible_distinguished X)).comp_eq_zero
    rw [F.map_id, Category.id_comp] at h
    rw [show (0 : X ⟶ Y) = (0 : X ⟶ 0) ≫ 0 by simp, F.map_comp, h, zero_comp]
  -- The images of the inclusions and projections of `Y ⊞ Y` make `F (Y ⊞ Y)` a direct sum.
  have h (Y : D) : F.map (biprod.fst : Y ⊞ Y ⟶ Y) ≫ F.map biprod.inl +
      F.map (biprod.snd : Y ⊞ Y ⟶ Y) ≫ F.map biprod.inr = 𝟙 _ := by
    have hp : IsExactPair (F.map (biprod.inl : Y ⟶ Y ⊞ Y)) (F.map (biprod.snd : Y ⊞ Y ⟶ Y)) :=
      isExactPair_map hF (binaryBiproductTriangle_distinguished Y Y)
    have h₁ : F.map (biprod.inl : Y ⟶ Y ⊞ Y) ≫ F.map biprod.fst = 𝟙 _ := by
      rw [← F.map_comp, biprod.inl_fst, F.map_id]
    have h₂ : F.map (biprod.inr : Y ⟶ Y ⊞ Y) ≫ F.map biprod.snd = 𝟙 _ := by
      rw [← F.map_comp, biprod.inr_snd, F.map_id]
    have h₃ : F.map (biprod.inr : Y ⟶ Y ⊞ Y) ≫ F.map biprod.fst = 0 := by
      rw [← F.map_comp, biprod.inr_fst, h₀]
    obtain ⟨φ, hφ⟩ := hp.exists_eq_comp (F.map (biprod.fst : Y ⊞ Y ⟶ Y) ≫ F.map biprod.inl +
      F.map (biprod.snd : Y ⊞ Y ⟶ Y) ≫ F.map biprod.inr - 𝟙 _)
      (by simp [Preadditive.sub_comp, h₂, hp.comp_eq_zero])
    have hφ' : 0 = φ := by
      simpa [Preadditive.sub_comp, h₁, h₃] using congrArg (· ≫ F.map biprod.fst) hφ
    rwa [← hφ', zero_comp, sub_eq_zero] at hφ
  refine ⟨fun {X Y f g} ↦ ?_⟩
  have e : f + g = biprod.lift f g ≫ biprod.desc (𝟙 Y) (𝟙 Y) := by simp
  rw [e, F.map_comp, ← Category.comp_id (F.map (biprod.lift f g)), ← h Y]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, ← F.map_comp,
    biprod.lift_fst_assoc, biprod.lift_snd_assoc, biprod.inl_desc, biprod.inr_desc,
    Category.comp_id]

variable [F.Additive]

include hle hge in
/-- If the bounds of `X` and `Y` do not meet, then all maps are zero in both categories. -/
private theorem bijective_of_lt {X Y : D} {m n : ℤ} (hX : t.IsLE X n) (hY : t.IsGE Y m)
    (h : n < m) : Function.Bijective (F.map : (X ⟶ Y) → _) := by
  have := hle X n hX
  have := hge Y m hY
  exact ⟨fun f g _ ↦ (t.zero f n m).trans (t.zero g n m).symm,
    fun f ↦ ⟨0, (F.map_zero _ _).trans (t'.zero f n m).symm⟩⟩

include hF hle hge in
/-- The maps from the shifts of a cell to an object that is bounded on the left. -/
private theorem bijective_from_cell {K : D} (hK : t.IsLE K 0)
    (h : ∀ Y, t.heart Y → ∀ a b : ℤ, a ≤ b → Function.Bijective (F.map : (K⟦a⟧ ⟶ Y⟦b⟧) → _))
    (a : ℤ) (k : ℕ) : ∀ (m : ℤ) (Y : D), t.IsGE Y m → -a - m < k →
      Function.Bijective (F.map : (K⟦a⟧ ⟶ Y) → _) := by
  have hK' : t.IsLE (K⟦a⟧) (-a) := t.isLE_shift K 0 a (-a)
  induction k with
  | zero => exact fun m Y hY hm ↦ bijective_of_lt hle hge hK' hY (by lia)
  | succ k ih =>
    intro m Y hY hm
    let T := (t.triangleLTGE (m + 1)).obj Y
    have hT : T ∈ distTriang D := t.triangleLTGE_distinguished (m + 1) Y
    have hT' := inv_rot_of_distTriang T hT
    have h₃ : t.IsGE T.obj₃ (m + 1) := t.isGE_truncGE_obj Y (m + 1) (m + 1)
    have h₃' : t.IsGE (T.obj₃⟦(-1 : ℤ)⟧) (m + 2) := t.isGE_shift T.obj₃ (m + 1) (-1) (m + 2)
    have h₁ : t.IsLE T.obj₁ m := t.isLE_truncLT_obj Y (m + 1) m
    have h₁' : t.IsGE T.obj₁ m := t.isGE₂ _ hT' m (t.isGE_of_ge (T.obj₃⟦(-1 : ℤ)⟧) m (m + 2)) hY
    -- The lowest cohomology of `Y` is a shift of an object of the heart.
    have key (b : ℤ) : Function.Bijective (F.map : (K⟦a⟧ ⟶ T.obj₁⟦b⟧) → _) := by
      obtain hb | hb := lt_or_ge (b - m) a
      · exact bijective_of_lt hle hge hK' (t.isGE_shift T.obj₁ m b (m - b)) (by lia)
      · exact bijective_map_of_iso F (.refl _)
          ((shiftFunctorAdd' D m (b - m) b (by lia)).app T.obj₁).symm
          (h _ ((t.mem_heart_iff _).2 ⟨t.isLE_shift T.obj₁ m m 0, t.isGE_shift T.obj₁ m m 0⟩) a
            (b - m) hb)
    have key₀ := bijective_map_of_iso F (.refl _) ((shiftFunctorZero D ℤ).app T.obj₁) (key 0)
    have h₃ := ih (m + 1) _ h₃ (by lia)
    exact ⟨(injective_iff_map_eq_zero (F.mapAddHom : (_ ⟶ Y) →+ _)).2
        (injective_to (isExactPair_of_distTriang hT') (isExactPair_map hF hT')
          (isExactPair_of_distTriang hT) (fun φ hφ ↦ key₀.1 (hφ.trans (F.map_zero _ _).symm))
          (fun φ hφ ↦ h₃.1 (hφ.trans (F.map_zero _ _).symm)) (ih (m + 2) _ h₃' (by lia)).2),
      surjective_to (isExactPair_map hF hT)
          (isExactPair_of_distTriang (rot_of_distTriang T hT)) key₀.2 h₃.2
          fun φ hφ ↦ (key 1).1 (hφ.trans (F.map_zero _ _).symm)⟩

/-- The middle object of a distinguished triangle can be replaced by an isomorphic object. -/
private theorem exists_distTriang_of_iso {T : Triangle D} (hT : T ∈ distTriang D) {X : D}
    (e : T.obj₂ ≅ X) : ∃ (f : T.obj₁ ⟶ X) (g : X ⟶ T.obj₃) (h : T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang D := by
  obtain ⟨X₁, X₂, X₃, f, g, h⟩ := T
  exact ⟨f ≫ e.hom, e.inv ≫ g, h, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp) (by simp))⟩

/-- Let `F` be a t-exact functor that maps the first two maps of a distinguished triangle to the
first two maps of a distinguished triangle. Let `P` be a class of cells: every object that is
bounded above by `0` is an extension of an object that is bounded above by `-1` by a cell. If `F` is
bijective on the maps from `K⟦a⟧` to `Y⟦b⟧` for all cells `K`, all objects `Y` of the heart and all
`a ≤ b`, then `F` is bijective on the maps from an object that is bounded above to an object that is
bounded below. -/
theorem bijective_map_of_isLE_of_isGE {F : D ⥤ E} {t : TStructure D} {t' : TStructure E}
    (P : ObjectProperty D)
    (hF : ∀ T ∈ distTriang D, ∃ δ, Triangle.mk (F.map T.mor₁) (F.map T.mor₂) δ ∈ distTriang E)
    (hle : ∀ X n, t.IsLE X n → t'.IsLE (F.obj X) n)
    (hge : ∀ X n, t.IsGE X n → t'.IsGE (F.obj X) n) (hP : ∀ K, P K → t.IsLE K 0)
    (hX : ∀ X, t.IsLE X 0 → ∃ (K Z : D) (f : K ⟶ X) (g : X ⟶ Z) (h : Z ⟶ K⟦(1 : ℤ)⟧),
      P K ∧ t.IsLE Z (-1) ∧ Triangle.mk f g h ∈ distTriang D)
    (h : ∀ K Y, P K → t.heart Y → ∀ a b : ℤ, a ≤ b →
      Function.Bijective (F.map : (K⟦a⟧ ⟶ Y⟦b⟧) → _))
    {X Y : D} {m n : ℤ} [t.IsLE X n] [t.IsGE Y m] : Function.Bijective (F.map : (X ⟶ Y) → _) := by
  have := additive_of_exists_distTriang hF
  replace hX (X : D) (n : ℤ) (hn : t.IsLE X n) : ∃ (K Z : D) (f : K⟦-n⟧ ⟶ X) (g : X ⟶ Z)
      (h : Z ⟶ K⟦-n⟧⟦(1 : ℤ)⟧), P K ∧ t.IsLE Z (n - 1) ∧ Triangle.mk f g h ∈ distTriang D := by
    obtain ⟨K, Z, f, g, h, hK, hZ, hT⟩ := hX (X⟦n⟧) (t.isLE_shift X n n 0)
    obtain ⟨f', g', h', hT'⟩ :=
      exists_distTriang_of_iso (Triangle.shift_distinguished _ hT (-n))
        ((shiftFunctorCompIsoId D n (-n) (by lia)).app X)
    exact ⟨K, Z⟦-n⟧, f', g', h', hK, t.isLE_shift Z (-1) (-n) (n - 1), hT'⟩
  suffices H : ∀ (k : ℕ) (n m : ℤ) (X Y : D), t.IsLE X n → t.IsGE Y m → n - m < k →
      Function.Bijective (F.map : (X ⟶ Y) → _) from
    H (n - m + 1).toNat n m X Y inferInstance inferInstance (by lia)
  intro k
  induction k with
  | zero => exact fun n m X Y hX hY hk ↦ bijective_of_lt hle hge hX hY (by lia)
  | succ k ih =>
    have cell (K Y : D) (hK : P K) (m a : ℤ) (hY : t.IsGE Y m) :
        Function.Bijective (F.map : (K⟦a⟧ ⟶ Y) → _) :=
      bijective_from_cell hF hle hge (hP K hK) (h K · hK) a (-a - m + 1).toNat m Y hY (by lia)
    have inj (n m : ℤ) (X Y : D) (hX' : t.IsLE X n) (hY : t.IsGE Y m) (hk : n - m < ↑(k + 1))
        (φ : X ⟶ Y) (hφ : F.map φ = 0) : φ = 0 := by
      obtain ⟨K, Z, f, g, h, hK, hZ, hT⟩ := hX X n hX'
      refine injective_from (isExactPair_of_distTriang hT)
        (isExactPair_of_distTriang (rot_of_distTriang _ hT))
        (isExactPair_map hF (rot_of_distTriang _ hT))
        (fun ψ hψ ↦ (cell K Y hK m _ hY).1 (hψ.trans (F.map_zero _ _).symm))
        (fun ψ hψ ↦ (ih (n - 1) m Z Y hZ hY (by lia)).1 (hψ.trans (F.map_zero _ _).symm))
        (bijective_map_of_iso F ((shiftFunctorAdd' D (-n) 1 _ rfl).app K) (.refl _)
          (cell K Y hK m _ hY)).2 φ hφ
    intro n m X Y hX' hY hk
    refine ⟨(injective_iff_map_eq_zero (F.mapAddHom : (X ⟶ Y) →+ _)).2 (inj n m X Y hX' hY hk), ?_⟩
    obtain ⟨K, Z, f, g, h, hK, hZ, hT⟩ := hX X n hX'
    exact surjective_from (isExactPair_of_distTriang (inv_rot_of_distTriang _ hT))
      (isExactPair_map hF hT) (cell K Y hK m _ hY).2
      (ih (n - 1) m Z Y hZ hY (by lia)).2
      (inj n m (Z⟦(-1 : ℤ)⟧) Y (t.isLE_shift Z (n - 1) (-1) n) hY hk)

end HigherAlgebra.Triangulated
