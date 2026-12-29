module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.PointwiseLeftKanRestriction

/-!
# Left Kan extensions with initial values

Let `P` be a full subcategory of a quasicategory `B` such that no edge leads from an object of `P`
to an object off `P`. Then the colimits that compute a left Kan extension from `P` at objects off
`P` are colimits of the empty diagram. So a functor on `B` is a left Kan extension from `P` exactly
when its values off `P` are initial.

For `B = Δ¹` and the vertex 1, this says that an arrow is a left Kan extension of its target exactly
when its source is initial. If the quasicategory has an initial object, then every object is the
target of such an arrow, and the target is a trivial Kan fibration on these arrows.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

/-- A vertex of the comma link at `x` gives an edge to `x` from an object of `P`. -/
private theorem nonempty_edge_of_commaLink {B : SSet.{u}} (P : ObjectProperty B.HomotopyCategory)
    (x : B _⦋0⦌) (k : (commaLink P x) _⦋0⦌) :
    ∃ y : B _⦋0⦌, P (HomotopyCategory.mk y) ∧ Nonempty (B.Edge y x) := by
  let i := (HigherToposTheory.fullSubcategory B P).ι
  let σ : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm x
  let y := (linkProjection i σ).app (op ⦋0⦌) k
  let k' : (Δ[0] : SSet.{u}) ⟶ commaLink P x := SSet.yonedaEquiv.symm k
  let E : (Δ[1] : SSet.{u}) ⟶ B := (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (k' ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ linkEvaluation i σ
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
    exact congrArg (stdSimplex.{u}.map) (show SimplexCategory.δ (0 : Fin 2) =
      AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ from by decide)
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
    exact congrArg (stdSimplex.{u}.map) (show SimplexCategory.δ (1 : Fin 2) =
      AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ from by decide)
  have hE₀ : stdSimplex.δ (0 : Fin 2) ≫ E = σ := by
    rw [reassoc_of% h₀, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    exact linkEvaluation_inr i σ
  have hE₁ : stdSimplex.δ (1 : Fin 2) ≫ E = k' ≫ linkProjection i σ ≫ i := by
    rw [reassoc_of% h₁, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      linkEvaluation_inl]
  refine ⟨y.1, (mem_fullSubcategory_obj_zero P y.1).1 y.2,
    ⟨SSet.Edge.mk (SSet.yonedaEquiv E) ?_ ?_⟩⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hE₁, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hE₀, Equiv.apply_symm_apply]

/-- If no edge leads from an object of `P` to an object off `P`, then a functor is a pointwise left
Kan extension from `P` exactly when its values off `P` are initial. -/
theorem isPointwiseLeftKan_iff_forall_isInitial {B C : SSet.{u}} [B.Quasicategory]
    [C.Quasicategory] (P : ObjectProperty B.HomotopyCategory)
    (hP : ∀ {x y : B _⦋0⦌}, B.Edge x y → P (HomotopyCategory.mk x) → P (HomotopyCategory.mk y))
    (F : B ⟶ C) :
    IsPointwiseLeftKan P F ↔
      ∀ x : B _⦋0⦌, ¬ P (HomotopyCategory.mk x) → IsInitial C (F.app (op ⦋0⦌) x) := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from C) :=
    (quasicategory_iff_innerFibration C).1 inferInstance
  have h (x : B _⦋0⦌) (hx : ¬ P (HomotopyCategory.mk x)) :
      IsColimitDiagram (inducedCommaCone P F x) ↔ IsInitial C (F.app (op ⦋0⦌) x) := by
    have hK : Limits.IsInitial (commaLink P x) := by
      refine isInitialOfNotNonempty ?_
      rintro ⟨k⟩
      obtain ⟨y, hy, ⟨e⟩⟩ := nonempty_edge_of_commaLink _ _ k
      exact hx (hP e hy)
    rw [isColimitDiagram_iff_isInitial_of_isInitial hK, inducedCommaCone, linkEvaluation_inr_assoc,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.yonedaEquiv_const]
  refine ⟨fun hF x hx => (h x hx).1 (hF x), fun hF x => ?_⟩
  by_cases hx : P (HomotopyCategory.mk x)
  · have hx' : P (vertexAt x 0) := by
      have h₀ : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
      simpa [vertexAt, h₀] using hx
    have hr := isRelativeColimitDiagram_inducedCommaCone_of_included (P := P)
      (p := terminal.from C) F x hx'
    rwa [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff] at hr
  · exact (h x hx).2 (hF x hx)

/-- The full subcategory of `Δ¹` on the vertex 1. -/
@[expose] def targetVertex : ObjectProperty (Δ[1] : SSet.{u}).HomotopyCategory :=
  fun x => HomotopyCategory.objEquiv x = stdSimplex.obj₀Equiv.symm 1

variable {C : SSet.{u}} [C.Quasicategory]

/-- An arrow is a left Kan extension of its target exactly when its source is initial. -/
theorem isPointwiseLeftKan_targetVertex_iff (g : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPointwiseLeftKan targetVertex g ↔
      IsInitial C (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [isPointwiseLeftKan_iff_forall_isInitial]
  · refine ⟨fun h => h _ fun h₀ => ?_, fun h x hx => ?_⟩
    · have h₁ : (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) =
        stdSimplex.obj₀Equiv.symm 1 := h₀
      simpa using stdSimplex.obj₀Equiv.symm.injective h₁
    · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      match i with
      | 0 => exact h
      | 1 => exact absurd rfl hx
  · intro x y e hx
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    have h := (stdSimplex.asOrderHom e.edge).monotone (Fin.zero_le 1)
    have h₀ := congrArg stdSimplex.obj₀Equiv (e.src_eq.trans hx)
    have h₁ := congrArg stdSimplex.obj₀Equiv e.tgt_eq
    rw [Equiv.apply_symm_apply] at h₀ h₁
    change stdSimplex.asOrderHom e.edge 0 = 1 at h₀
    change stdSimplex.asOrderHom e.edge 1 = j at h₁
    rw [h₀, h₁] at h
    exact congrArg stdSimplex.obj₀Equiv.symm (le_antisymm (Fin.le_last j) h)

private theorem range_δ_zero : Subcomplex.range (stdSimplex.δ.{u} (0 : Fin 2)) =
    HigherToposTheory.fullSubcategory (Δ[1] : SSet.{u}) targetVertex := by
  apply le_antisymm
  · apply range_le_fullSubcategory_of_vertices
    intro x
    change (stdSimplex.δ.{u} (0 : Fin 2)).app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 1
    apply stdSimplex.obj₀Equiv.injective
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i; rfl
  · rintro ⟨n⟩ x hx
    rw [mem_fullSubcategory_obj] at hx
    have hv (j : Fin (n.len + 1)) : stdSimplex.asOrderHom x j = 1 :=
      congrArg stdSimplex.obj₀Equiv (hx (SimplexCategory.const ⦋0⦌ n j))
    exact ⟨(stdSimplex.isTerminalObj₀.from Δ[1]).app _ x,
      stdSimplex.ext _ _ fun j => (hv j).symm⟩

private noncomputable def targetVertexIso :
    (Δ[0] : SSet.{u}) ≅
      (HigherToposTheory.fullSubcategory (Δ[1] : SSet.{u}) targetVertex : SSet.{u}) :=
  asIso (Subcomplex.toRange (stdSimplex.δ.{u} (0 : Fin 2))) ≪≫ Subcomplex.eqToIso range_δ_zero

private theorem targetVertexIso_hom_ι : targetVertexIso.{u}.hom ≫
    (HigherToposTheory.fullSubcategory _ targetVertex).ι = stdSimplex.δ 0 := rfl

omit [C.Quasicategory] in
private theorem exists_arrow {t z : C _⦋0⦌} (ht : IsInitial C t) :
    ∃ g : (Δ[1] : SSet.{u}) ⟶ C, g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = t ∧
      stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const z := by
  obtain ⟨e, h₁, h₀⟩ := ht.exists_hom z
  let e' : C.Edge t z := .mk e h₁ h₀
  refine ⟨SSet.yonedaEquiv.symm e, ?_, ?_⟩
  · have h := congrArg SSet.yonedaEquiv (e'.δ_one_yonedaEquiv_symm)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    rw [← h]
    congr 1
    apply stdSimplex.obj₀Equiv.injective
    rfl
  · exact e'.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)

omit [C.Quasicategory] in
private theorem isIso_evalAtVertex_point (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsIso (evalAtVertex v C) := by
  refine ⟨curry (CartesianMonoidalCategory.snd _ _), ?_, ?_⟩
  · apply uncurry_injective
    have h : CartesianMonoidalCategory.snd _ _ ≫
        CartesianMonoidalCategory.lift (SSet.const v) (𝟙 ((ihom (Δ[0] : SSet.{u})).obj C)) =
          𝟙 _ := CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
          Category.id_comp])
    rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      ← Category.id_comp (evalAtVertex v C), comp_evalAtVertex, ← Category.assoc, h,
      Category.id_comp]
  · rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-- If `C` has an initial object, then the target is a trivial Kan fibration on the arrows of `C`
that are left Kan extensions of their target. -/
theorem trivialKanFibrations_evalAtVertex_one (hC : ∃ t : C _⦋0⦌, IsInitial C t)
    {L : ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory}
    (hL : ∀ g : (Δ[1] : SSet.{u}) ⟶ C, L (HomotopyCategory.mk (functionSpaceVertexEquiv _ C g)) ↔
      IsPointwiseLeftKan targetVertex g) :
    trivialKanFibrations ((HigherToposTheory.fullSubcategory _ L).ι ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) C) := by
  let A := (ihom (Δ[0] : SSet.{u})).obj C
  let M : ObjectProperty A.HomotopyCategory := ⊤
  let s : (HigherToposTheory.fullSubcategory _ L : SSet.{u}) ⟶
      (HigherToposTheory.fullSubcategory A M : SSet.{u}) :=
    Subcomplex.lift ((HigherToposTheory.fullSubcategory _ L).ι ≫
        (pre (stdSimplex.δ (0 : Fin 2))).app C)
      (range_le_fullSubcategory_of_vertices _ _ fun _ => trivial)
  have hs : trivialKanFibrations s := by
    refine trivialKanFibrations_restriction_of_isPointwiseLeftKan (P := targetVertex) (M := M)
      (L := L) targetVertexIso targetVertexIso_hom_ι
      (fun g => (hL g).trans (and_iff_left trivial).symm) (fun F₀ _ x => ?_) (Subcomplex.lift_ι _ _)
    obtain ⟨t, ht⟩ := hC
    obtain ⟨g, h₀, h₁⟩ := exists_arrow (z := SSet.yonedaEquiv F₀) ht
    refine ⟨inducedCommaCone targetVertex g x, ?_,
      (isPointwiseLeftKan_targetVertex_iff g).2 (h₀ ▸ ht) x⟩
    have hF : F₀ = targetVertexIso.hom ≫
        (HigherToposTheory.fullSubcategory _ targetVertex).ι ≫ g := by
      rw [← Category.assoc, targetVertexIso_hom_ι, h₁, ← SSet.yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply]
    rw [inducedCommaCone, linkEvaluation_inl_assoc, hF, Iso.inv_hom_id_assoc]
  have hi : IsIso (HigherToposTheory.fullSubcategory A M).ι := by
    have : HigherToposTheory.fullSubcategory A M = ⊤ := top_le_iff.1 fun _ _ _ _ => trivial
    rw [this]; infer_instance
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hv : IsIso (evalAtVertex v C) := isIso_evalAtVertex_point v
  have he : (HigherToposTheory.fullSubcategory _ L).ι ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) C =
      s ≫ (HigherToposTheory.fullSubcategory A M).ι ≫ evalAtVertex v C := by
    rw [Subcomplex.lift_ι_assoc, Category.assoc]
    rfl
  rw [he]
  exact trivialKanFibrations.comp_mem _ _ hs (trivialKanFibrations.of_isIso _)

end HigherAlgebra.Limits
