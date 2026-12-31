module

public import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

/-!
# Subcategories that are determined by their edges

The library HigherToposTheory calls a subcomplex `A` of a simplicial set `X` edge-determined
(`HigherToposTheory.IsEdgeDeterminedSubcomplex`) if a map to `X` factors through `A` as soon as it
sends all edges to `A`. This means that `A` contains a simplex as soon as it contains all its edges
(`isEdgeDeterminedSubcomplex_iff`). Suppose that `A` is edge-determined. If the edges of `A` are closed under composition, then `A` has the lifting
property for inner horns in `X` (`innerFibration_ι_of_edges`), because every inner horn of dimension
at least 3 contains all edges. If `X` is a quasicategory and `A` contains all equivalences whose
source lies in `A`, then equivalences lift as well, so that the inclusion is a categorical fibration
(`quasicategory_and_categoricalFibrations_ι_of_edges`).

Conversely, a subcomplex whose inclusion is an inner fibration is edge-determined
(`isEdgeDeterminedSubcomplex_of_innerFibration`).
-/

public section

open CategoryTheory HigherToposTheory HomotopicalAlgebra Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

variable {S : SSet.{u}} {A : S.Subcomplex}

/-- A subcomplex is edge-determined if and only if it contains a simplex as soon as it contains all
its edges. -/
theorem isEdgeDeterminedSubcomplex_iff : IsEdgeDeterminedSubcomplex A ↔
    ∀ (n : ℕ) (σ : S _⦋n⦌), (∀ θ : ⦋1⦌ ⟶ ⦋n⦌, S.map θ.op σ ∈ A.obj _) → σ ∈ A.obj _ := by
  constructor
  · intro h n σ hσ
    refine h (SSet.yonedaEquiv.symm σ) (fun e ↦ ?_) _
      ⟨stdSimplex.objEquiv.symm (𝟙 _), SSet.yonedaEquiv.apply_symm_apply σ⟩
    obtain ⟨θ, rfl⟩ := stdSimplex.{u}.map_surjective e
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, ← SSet.yonedaEquiv_naturality,
      Equiv.apply_symm_apply]
    exact hσ θ
  · rintro h T χ hχ ⟨n⟩ _ ⟨x, rfl⟩
    refine h _ _ fun θ ↦ ?_
    rw [← NatTrans.naturality_apply]
    refine hχ (SSet.yonedaEquiv.symm (T.map θ.op x)) _
      ⟨stdSimplex.objEquiv.symm (𝟙 _), congrArg (χ.app _) ?_⟩
    exact SSet.yonedaEquiv.apply_symm_apply (T.map θ.op x)

/-- Let `A` be an edge-determined subcomplex of `S`. If the edges of `A` are closed under
composition, then the inclusion of `A` is an inner fibration. -/
theorem innerFibration_ι_of_edges
    (hA : IsEdgeDeterminedSubcomplex A)
    (hcomp : ∀ τ : S _⦋2⦌, S.δ 2 τ ∈ A.obj _ → S.δ 0 τ ∈ A.obj _ → S.δ 1 τ ∈ A.obj _) :
    InnerFibration A.ι := by
  refine ⟨fun P Q j h ↦ ?_⟩
  rw [innerHornInclusions_eq_iSup] at h
  simp only [MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i, h0, hn⟩⟩ := h
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hf {k : ℕ} (x : Δ[n + 2] _⦋k⦌) (hx : x ∈ (horn (n + 2) i).obj _) :
      g.app _ x ∈ A.obj _ := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋k⦌)) ⟨x, hx⟩
    exact this ▸ (f.app _ ⟨x, hx⟩).2
  have hg {k : ℕ} (x : Δ[n + 2] _⦋k⦌) : g.app _ x ∈ A.obj _ := by
    refine isEdgeDeterminedSubcomplex_iff.1 hA _ _ fun θ ↦ ?_
    rw [← NatTrans.naturality_apply]
    generalize Δ[n + 2].map θ.op x = y
    cases n with
    | succ n => exact hf y (by rw [horn_obj_eq_univ i 1]; trivial)
    | zero =>
      obtain rfl : i = 1 := by
        clear hf sq f
        decide +revert
      obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective y
      have hδ (j : Fin 3) : g.app _ (stdSimplex.objEquiv.symm (SimplexCategory.δ j)) =
          S.δ j (g.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))) := by
        refine Eq.trans (congrArg _ ?_) (NatTrans.naturality_apply g (SimplexCategory.δ j).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)))
        exact congrArg stdSimplex.objEquiv.symm (Category.comp_id _).symm
      have hj (j : Fin 3) (hj : j ≠ 1) :
          S.δ j (g.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))) ∈ A.obj _ := by
        rw [← hδ]
        refine hf _ ((mem_horn_iff_notMem_range _ _).2 ⟨j, hj, ?_⟩)
        rintro ⟨x, hx⟩
        exact Fin.succAbove_ne j x hx
      by_cases hy : stdSimplex.objEquiv.symm φ ∈ (horn.{u} 2 1).obj _
      · exact hf _ hy
      · obtain rfl : φ = SimplexCategory.δ 1 := by
          rw [mem_horn_iff_notMem_range] at hy
          push Not at hy
          obtain ⟨a, ha⟩ := hy 0 (by decide)
          obtain ⟨b, hb⟩ := hy 2 (by decide)
          replace ha : φ.toOrderHom a = 0 := ha
          replace hb : φ.toOrderHom b = 2 := hb
          refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
          have h₀ := φ.toOrderHom.monotone (Fin.zero_le a)
          have h₁ := φ.toOrderHom.monotone (Fin.le_last b)
          rw [ha] at h₀
          rw [hb] at h₁
          fin_cases x
          · exact Fin.le_zero_iff.1 h₀
          · exact le_antisymm (Fin.le_last _) h₁
        rw [hδ]
        exact hcomp _ (hj 2 (by decide)) (hj 0 (by decide))
  refine ⟨⟨Subcomplex.lift g ?_, ?_, ?_⟩⟩
  · rintro ⟨k⟩ _ ⟨x, rfl⟩
    exact hg x
  · rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, sq.w]
  · exact Subcomplex.lift_ι _ _

/-- Let `S` be a quasicategory and let `A` be an edge-determined subcomplex of `S`. If the edges of
`A` are closed under composition, and `A` contains all equivalences whose source lies in `A`, then
`A` is a quasicategory and its inclusion is a categorical fibration. -/
theorem quasicategory_and_categoricalFibrations_ι_of_edges [S.Quasicategory]
    (hA : IsEdgeDeterminedSubcomplex A)
    (hcomp : ∀ τ : S _⦋2⦌, S.δ 2 τ ∈ A.obj _ → S.δ 0 τ ∈ A.obj _ → S.δ 1 τ ∈ A.obj _)
    (hiso : ∀ (x y : S _⦋0⦌) (e : Edge x y), IsIso (homMk e) → x ∈ A.obj _ → e.edge ∈ A.obj _) :
    (A : SSet.{u}).Quasicategory ∧ categoricalFibrations A.ι := by
  have hι := innerFibration_ι_of_edges hA hcomp
  have hq : (A : SSet.{u}).Quasicategory := quasicategory_of_innerFibration A.ι
  refine ⟨hq, (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
    ((Quasicategory.isCategoricalFibration_iff_exists_edge _).2 ⟨hι, ?_⟩)⟩
  rintro ⟨x, hx⟩ y (e : Edge x y) he
  replace he : IsIso (homMk e) := (EdgeClass.isEquivalenceEdge_edge_iff e).1 he
  have heA := hiso _ _ e he hx
  have hy : y ∈ A.obj _ := by
    rw [← e.tgt_eq]
    exact A.map (SimplexCategory.δ 0).op heA
  obtain ⟨e', he'⟩ : ∃ e' : Edge y x, homMk e' = inv (homMk e) :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (inv (homMk e))
  have heA' := hiso _ _ e' (by rw [he']; infer_instance) hy
  have key {a b : S _⦋0⦌} (f : Edge a b) (f' : Edge b a) (h : homMk f ≫ homMk f' = 𝟙 _)
      (hf : f.edge ∈ A.obj _) (hf' : f'.edge ∈ A.obj _) :
      homMk (f.toSubcomplex A hf) ≫ homMk (f'.toSubcomplex A hf') = 𝟙 _ := by
    rw [← HomotopyCategory.homMk_id] at h ⊢
    obtain ⟨τ⟩ := Quasicategory.nonempty_compStruct_iff.2 h
    refine HomotopyCategory.homMk_comp_homMk (τ.toSubcomplex A (isEdgeDeterminedSubcomplex_iff.1 hA _ _
      fun θ ↦ ?_))
    obtain ⟨j, hj⟩ : ∃ j, ∀ k, θ.toOrderHom k ≠ j := by
      obtain ⟨j, hj⟩ : ∃ j, j ≠ θ.toOrderHom 0 ∧ j ≠ θ.toOrderHom 1 := by
        generalize θ.toOrderHom 0 = a, θ.toOrderHom 1 = b
        decide +revert
      exact ⟨j, fun k ↦ by fin_cases k; exacts [hj.1.symm, hj.2.symm]⟩
    rw [← SimplexCategory.factor_δ_spec θ j hj, op_comp, Functor.map_comp_apply]
    refine A.map _ ?_
    fin_cases j
    · exact τ.d₀ ▸ hf'
    · exact τ.d₁ ▸ A.map (SimplexCategory.σ 0).op (f.src_eq ▸ A.map (SimplexCategory.δ 1).op hf)
    · exact τ.d₂ ▸ hf
  refine ⟨⟨y, hy⟩, e.toSubcomplex A heA, (EdgeClass.isEquivalenceEdge_edge_iff _).2
    ⟨homMk (e'.toSubcomplex A heA'), key e e' (by rw [he', IsIso.hom_inv_id]) heA heA',
      key e' e (by rw [he', IsIso.inv_hom_id]) heA' heA⟩, rfl⟩

/-- If the inclusion of `A` is an inner fibration, then `A` contains a simplex of dimension at least
2 as soon as it contains all its faces except the face opposite to the vertex 1. -/
theorem mem_of_δ_mem [InnerFibration A.ι] {n : ℕ} (σ : S _⦋n + 2⦌)
    (h : ∀ j : Fin (n + 3), j ≠ 1 → S.δ j σ ∈ A.obj _) : σ ∈ A.obj _ := by
  have hf {k : ℕ} (x : Δ[n + 2] _⦋k⦌) (hx : x ∈ (horn (n + 2) 1).obj _) :
      (SSet.yonedaEquiv.symm σ).app _ x ∈ A.obj _ := by
    obtain ⟨j, hj, hx⟩ := (mem_horn_iff_notMem_range _ _).1 hx
    obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    have hφ := SimplexCategory.factor_δ_spec φ j fun a ha ↦ hx ⟨a, ha⟩
    change S.map φ.op σ ∈ A.obj _
    rw [← hφ, op_comp, Functor.map_comp_apply]
    exact A.map _ (h j hj)
  let g : (Λ[n + 2, 1] : SSet.{u}) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift ((horn (n + 2) 1).ι ≫ SSet.yonedaEquiv.symm σ) (by
      rintro ⟨k⟩ _ ⟨x, rfl⟩
      exact hf x.1 x.2)
  have : HasLiftingProperty (horn.{u} (n + 2) 1).ι A.ι :=
    mem_innerFibrations A.ι _ (horn_ι_mem_innerHornInclusions (by simp)
      (by rw [Fin.lt_def]; simp))
  have sq : CommSq g (horn.{u} (n + 2) 1).ι A.ι (SSet.yonedaEquiv.symm σ) :=
    ⟨Subcomplex.lift_ι _ _⟩
  have h' := congrArg SSet.yonedaEquiv sq.fac_right
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
  rw [← h']
  exact (SSet.yonedaEquiv sq.lift).2

/-- If the inclusion of `A` is an inner fibration, then `A` is edge-determined. -/
theorem isEdgeDeterminedSubcomplex_of_innerFibration [InnerFibration A.ι] :
    IsEdgeDeterminedSubcomplex A := by
  refine isEdgeDeterminedSubcomplex_iff.2 fun n σ h ↦ ?_
  induction n with
  | zero =>
    have h' := A.map (SimplexCategory.δ 0).op (h (SimplexCategory.σ 0))
    rw [Set.mem_preimage, ← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (SimplexCategory.δ 0 ≫ _) (𝟙 _), op_id, Functor.map_id_apply] at h'
    exact h'
  | succ n ih =>
    cases n with
    | zero => simpa using h (𝟙 _)
    | succ n =>
      refine mem_of_δ_mem σ fun j _ ↦ ih _ fun θ ↦ ?_
      have := h (θ ≫ SimplexCategory.δ j)
      rwa [op_comp, Functor.map_comp_apply] at this

/-- Let `S` be a quasicategory and let `A` be a subcomplex whose inclusion is an inner fibration. If
`A` contains all equivalences whose source lies in `A`, then its inclusion is a categorical
fibration. -/
theorem categoricalFibrations_ι_of_innerFibration [S.Quasicategory] [InnerFibration A.ι]
    (hiso : ∀ (x y : S _⦋0⦌) (e : Edge x y), IsIso (homMk e) → x ∈ A.obj _ → e.edge ∈ A.obj _) :
    categoricalFibrations A.ι :=
  (quasicategory_and_categoricalFibrations_ι_of_edges
    isEdgeDeterminedSubcomplex_of_innerFibration
    (fun τ h₂ h₀ ↦ A.map (SimplexCategory.δ 1).op (mem_of_δ_mem τ fun j hj ↦ by
      fin_cases j
      exacts [h₀, (hj rfl).elim, h₂])) hiso).2

/-- The range of an injective inner fibration is included by an inner fibration. -/
theorem innerFibration_range_ι {T : SSet.{u}} (U : T ⟶ S) [Mono U] [InnerFibration U] :
    InnerFibration (Subcomplex.range U).ι := by
  have hA : Subcomplex.toRange U ≫ (Subcomplex.range U).ι = U := Subfunctor.toRange_ι U
  have hU : IsIso (Subcomplex.toRange U) := inferInstanceAs (IsIso (Subfunctor.toRange U))
  exact (innerFibration_iff _).2 ((innerFibrations.arrow_mk_iso_iff
    (Arrow.isoMk (asIso (Subcomplex.toRange U)) (Iso.refl _)
      (hA.trans (Category.comp_id _).symm))).1 ((innerFibration_iff _).1 ‹_›))

/-- Let `U` be an inner fibration of quasicategories that is injective. If the range of `U` contains
all equivalences whose source lies in it, then `U` is a categorical fibration. -/
theorem categoricalFibrations_of_mono {T : SSet.{u}} (U : T ⟶ S) [S.Quasicategory] [Mono U]
    [InnerFibration U] (hiso : ∀ (x y : S _⦋0⦌) (e : Edge x y), IsIso (homMk e) →
      x ∈ Set.range (U.app (op ⦋0⦌)) → e.edge ∈ Set.range (U.app (op ⦋1⦌))) :
    categoricalFibrations U := by
  have hA : Subcomplex.toRange U ≫ (Subcomplex.range U).ι = U := Subfunctor.toRange_ι U
  have hU : IsIso (Subcomplex.toRange U) := inferInstanceAs (IsIso (Subfunctor.toRange U))
  have := innerFibration_range_ι U
  have h := categoricalFibrations_ι_of_innerFibration (A := Subcomplex.range U) hiso
  rw [← hA]
  exact MorphismProperty.comp_mem _ _ _ (categoricalFibrations.of_isIso _) h

end HigherAlgebra.AdjointableDiagrams
