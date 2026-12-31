module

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

Let `X` be a simplicial set and let `A` be a subcomplex that contains a simplex as soon as it
contains all its edges. If the edges of `A` are closed under composition, then `A` has the lifting
property for inner horns in `X` (`innerFibration_ι_of_edges`), because every inner horn of dimension
at least 3 contains all edges. If `X` is a quasicategory and `A` contains all equivalences whose
source lies in `A`, then equivalences lift as well, so that the inclusion is a categorical fibration
(`quasicategory_and_categoricalFibrations_ι_of_edges`).
-/

public section

open CategoryTheory HigherToposTheory HomotopicalAlgebra Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

variable {S : SSet.{u}} {A : S.Subcomplex}

/-- Let `A` be a subcomplex of `S` that contains a simplex as soon as it contains all its edges. If
the edges of `A` are closed under composition, then the inclusion of `A` is an inner fibration. -/
theorem innerFibration_ι_of_edges
    (hA : ∀ (n : ℕ) (σ : S _⦋n⦌), (∀ θ : ⦋1⦌ ⟶ ⦋n⦌, S.map θ.op σ ∈ A.obj _) → σ ∈ A.obj _)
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
    refine hA _ _ fun θ ↦ ?_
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

/-- Let `S` be a quasicategory and let `A` be a subcomplex of `S` that contains a simplex as soon as
it contains all its edges. If the edges of `A` are closed under composition, and `A` contains all
equivalences whose source lies in `A`, then `A` is a quasicategory and its inclusion is a
categorical fibration. -/
theorem quasicategory_and_categoricalFibrations_ι_of_edges [S.Quasicategory]
    (hA : ∀ (n : ℕ) (σ : S _⦋n⦌), (∀ θ : ⦋1⦌ ⟶ ⦋n⦌, S.map θ.op σ ∈ A.obj _) → σ ∈ A.obj _)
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
    refine HomotopyCategory.homMk_comp_homMk (τ.toSubcomplex A (hA _ _ fun θ ↦ ?_))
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

end HigherAlgebra.AdjointableDiagrams
