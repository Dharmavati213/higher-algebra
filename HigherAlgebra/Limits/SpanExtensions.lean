module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.PushoutPasting
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.RightKanExtensionLocality
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.PointwiseRightKanRestriction
import all HigherToposTheory.Chapter5.KappaRightExactSubcategoryColimits
import all HigherToposTheory.Chapter6.ToposRepresentability

/-!
# Spans with a final second leg

A span whose second leg ends in a final vertex is a pointwise right Kan extension of its first leg.
In a quasicategory with a final vertex, restriction to the first leg is therefore a trivial Kan
fibration from such spans to arrows. Whether the span has a colimit depends only on the first leg.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsPointed IsZero IsFinal IsInitial)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits.Span

/-- The vertices of the span on its first leg. -/
private def legObjects : ObjectProperty (Λ[2, 0] : SSet.{u}).HomotopyCategory := fun x =>
  SSet.stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x).val ≠ (2 : Fin 3)

/-- The end of the second leg of a span. -/
@[expose] def legEnd : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
  SSet.horn₂₀.ι₀₂.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)

/-- The shape of spans is a quasicategory. -/
theorem quasicategory_span : (Λ[2, 0] : SSet.{u}).Quasicategory :=
  quasicategory_of_iso horn20IsoNerveSpan

private theorem legObjects_iff (x : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
    ¬ legObjects (SSet.HomotopyCategory.mk x) ↔ x = legEnd := by
  change ¬ SSet.stdSimplex.obj₀Equiv x.val ≠ (2 : Fin 3) ↔ _
  rw [not_not]
  constructor
  · intro h
    apply Subtype.ext
    apply SSet.stdSimplex.obj₀Equiv.injective
    rw [h]; rfl
  · rintro rfl; rfl

private theorem range_leg : SSet.Subcomplex.range (SSet.horn₂₀.ι₀₁.{u}) =
    HigherToposTheory.fullSubcategory (Λ[2, 0] : SSet.{u}) legObjects := by
  apply le_antisymm
  · apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    change SSet.stdSimplex.obj₀Equiv ((SSet.horn₂₀.ι₀₁.{u}).app (op ⦋0⦌) _).val ≠ (2 : Fin 3)
    fin_cases i <;> decide
  · rintro ⟨n⟩ x hx
    rw [mem_fullSubcategory_obj] at hx
    have hv (j : Fin (n.len + 1)) : SSet.stdSimplex.asOrderHom x.val j ≠ (2 : Fin 3) :=
      hx (SimplexCategory.const ⦋0⦌ n j)
    refine ⟨(SSet.stdSimplex.σ (1 : Fin 2)).app _ x.val, Subtype.ext ?_⟩
    change ((SSet.horn₂₀.ι₀₁.{u} ≫ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι).app _
      ((SSet.stdSimplex.σ (1 : Fin 2)).app _ x.val)) = x.val
    apply SSet.stdSimplex.ext
    intro j
    have key : ∀ k : Fin 3, k ≠ 2 →
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SimplexCategory.σ (1 : Fin 2)).toOrderHom k) = k := by
      decide
    exact key _ (hv j)

private instance : Mono (SSet.horn₂₀.ι₀₁.{u}) := by
  have h : Mono (SSet.horn₂₀.ι₀₁.{u} ≫ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι) :=
    inferInstanceAs (Mono (SSet.stdSimplex.δ (2 : Fin 3)))
  exact mono_of_mono _ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι

/-- The first leg as a full subcategory of the span. -/
private noncomputable def legIso : (Δ[1] : SSet.{u}) ≅
    (HigherToposTheory.fullSubcategory (Λ[2, 0] : SSet.{u}) legObjects : SSet.{u}) :=
  asIso (SSet.Subcomplex.toRange SSet.horn₂₀.ι₀₁.{u}) ≪≫ SSet.Subcomplex.eqToIso range_leg

private theorem legIso_hom_ι : legIso.{u}.hom ≫ (HigherToposTheory.fullSubcategory _ legObjects).ι =
    SSet.horn₂₀.ι₀₁.{u} := rfl

variable {C : SSet.{u}} [C.Quasicategory]

private theorem rightKan_of_final (F : (Λ[2, 0] : SSet.{u}) ⟶ C)
    (hF : IsFinal C (F.app (op ⦋0⦌) legEnd)) : IsPointwiseRightKan legObjects F := by
  let := quasicategory_span.{u}
  refine isPointwiseRightKan_of_isFinal _ F (fun {x y} e hy hx => hy ?_) fun x hx => ?_
  · -- the span has no edge from the end of the second leg to the first leg
    have hle : SSet.stdSimplex.obj₀Equiv x.val ≤ SSet.stdSimplex.obj₀Equiv y.val := by
      have h := (SSet.stdSimplex.asOrderHom e.edge.val).monotone (Fin.zero_le 1)
      have h1 := congrArg (fun z : (Λ[2, 0] : SSet.{u}) _⦋0⦌ => SSet.stdSimplex.obj₀Equiv z.val) e.src_eq
      have h0 := congrArg (fun z : (Λ[2, 0] : SSet.{u}) _⦋0⦌ => SSet.stdSimplex.obj₀Equiv z.val) e.tgt_eq
      dsimp only at h1 h0
      rw [← h1, ← h0]
      exact h
    have hx' : SSet.stdSimplex.obj₀Equiv x.val = (2 : Fin 3) := hx
    change SSet.stdSimplex.obj₀Equiv y.val = (2 : Fin 3)
    rw [hx'] at hle
    exact le_antisymm (Fin.le_last _) hle
  · rw [(legObjects_iff x).1 hx]; exact hF

omit [C.Quasicategory] in
/-- An arrow extends to a span whose second leg ends in a given final vertex. -/
theorem exists_span (f : (Δ[1] : SSet.{u}) ⟶ C) {t : C _⦋0⦌} (ht : IsFinal C t) :
    ∃ F : (Λ[2, 0] : SSet.{u}) ⟶ C, SSet.horn₂₀.ι₀₁ ≫ F = f ∧ F.app (op ⦋0⦌) legEnd = t := by
  obtain ⟨e, h1, h0⟩ := ht.exists_hom (C.δ 1 (SSet.yonedaEquiv f))
  have w : SSet.stdSimplex.δ (1 : Fin 2) ≫ f =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, h1]
  refine ⟨SSet.horn₂₀.isPushout.desc f (SSet.yonedaEquiv.symm e) w,
    SSet.horn₂₀.isPushout.inl_desc _ _ _, ?_⟩
  change (SSet.horn₂₀.ι₀₂ ≫ SSet.horn₂₀.isPushout.desc f (SSet.yonedaEquiv.symm e) w).app _ _ = t
  rw [SSet.horn₂₀.isPushout.inr_desc, ← h0]
  have h := SSet.stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e) (0 : Fin 2)
  rw [Equiv.apply_symm_apply] at h
  rw [← h]
  change _ = (SSet.yonedaEquiv.symm e).app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)))
  congr 1
  apply SSet.stdSimplex.obj₀Equiv.injective
  rfl

private theorem areHomotopic_unop {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map g)) : AreHomotopic f g := by
  let : B.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have h2 := ((areHomotopic_op h).comp_left (SSet.opFunctorCompOpFunctorIso.inv.app A)).comp_right
    (SSet.opFunctorCompOpFunctorIso.hom.app B)
  have e (k : A ⟶ B) : (SSet.opFunctorCompOpFunctorIso.inv.app A ≫
      SSet.opFunctor.map (SSet.opFunctor.map k)) ≫ SSet.opFunctorCompOpFunctorIso.hom.app B = k := by
    rw [Category.assoc]
    have := SSet.opFunctorCompOpFunctorIso.hom.naturality k
    change SSet.opFunctor.map (SSet.opFunctor.map k) ≫ _ = _ ≫ k at this
    rw [this, Iso.inv_hom_id_app_assoc]
  rwa [e, e] at h2

/-- Two spans with the same first leg whose second legs end in final vertices are homotopic. -/
private theorem areHomotopic_span {F F' : (Λ[2, 0] : SSet.{u}) ⟶ C} (hF : IsPointwiseRightKan legObjects F)
    (hF' : IsPointwiseRightKan legObjects F') (h : SSet.horn₂₀.ι₀₁ ≫ F = SSet.horn₂₀.ι₀₁ ≫ F') :
    AreHomotopic F F' := by
  let := quasicategory_span.{u}
  refine areHomotopic_unop (hF.areHomotopic_op hF' ?_)
  rw [← cancel_epi legIso.hom, ← Category.assoc, ← Category.assoc, legIso_hom_ι, h]

private theorem isFinal_of_areHomotopic {A : SSet.{u}} {f g : A ⟶ C} (h : AreHomotopic f g)
    (a : A _⦋0⦌) (hf : IsFinal C (f.app (op ⦋0⦌) a)) : IsFinal C (g.app (op ⦋0⦌) a) :=
  isFinal_of_nonempty_iso hf (h.iso_app_zero a)

private theorem rightKan_iff (hC : ∃ t : C _⦋0⦌, IsFinal C t) (F : (Λ[2, 0] : SSet.{u}) ⟶ C) :
    IsPointwiseRightKan legObjects F ↔ IsFinal C (F.app (op ⦋0⦌) legEnd) := by
  refine ⟨fun h => ?_, rightKan_of_final F⟩
  obtain ⟨t, ht⟩ := hC
  obtain ⟨F', h1, h2⟩ := exists_span (SSet.horn₂₀.ι₀₁ ≫ F) ht
  have hF' : IsFinal C (F'.app (op ⦋0⦌) legEnd) := h2 ▸ ht
  exact isFinal_of_areHomotopic (areHomotopic_span (rightKan_of_final F' hF') h h1) legEnd hF'

/-- Restriction to the first leg, on spans whose second leg ends in a final vertex. -/
theorem trivialKanFibrations_firstLeg (hC : ∃ t : C _⦋0⦌, IsFinal C t)
    {L : ObjectProperty ((ihom (Λ[2, 0] : SSet.{u})).obj C).HomotopyCategory}
    {M : ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory}
    (hL : ∀ F : (Λ[2, 0] : SSet.{u}) ⟶ C,
      L (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ C F)) ↔
        IsFinal C (F.app (op ⦋0⦌) legEnd) ∧
        M (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ C (SSet.horn₂₀.ι₀₁ ≫ F))))
    {s : (HigherToposTheory.fullSubcategory _ L : SSet.{u}) ⟶
      (HigherToposTheory.fullSubcategory _ M : SSet.{u})}
    (hs : s ≫ (HigherToposTheory.fullSubcategory _ M).ι =
      (HigherToposTheory.fullSubcategory _ L).ι ≫ (pre SSet.horn₂₀.ι₀₁).app C) :
    trivialKanFibrations s := by
  let := quasicategory_span.{u}
  refine trivialKanFibrations_restriction_of_isPointwiseRightKan legIso legIso_hom_ι
    (fun F => ?_) (fun f _ x => ?_) hs
  · rw [rightKan_iff hC]; exact hL F
  · obtain ⟨t, ht⟩ := hC
    obtain ⟨F, rfl, h2⟩ := exists_span f ht
    refine ⟨inducedRightCommaCone legObjects F x, ?_, rightKan_of_final F (h2 ▸ ht) x⟩
    rw [inducedRightCommaCone, coLinkEvaluation_inr_assoc, ← legIso_hom_ι, Category.assoc,
      Iso.inv_hom_id_assoc]

/-- Having a colimit does not depend on the choice of the second leg. -/
theorem exists_colimit_of_firstLeg_eq {F F' : (Λ[2, 0] : SSet.{u}) ⟶ C}
    (hF : IsFinal C (F.app (op ⦋0⦌) legEnd)) (hF' : IsFinal C (F'.app (op ⦋0⦌) legEnd))
    (h : SSet.horn₂₀.ι₀₁ ≫ F = SSet.horn₂₀.ι₀₁ ≫ F')
    (hc : ∃ c, simplicialJoinInl _ Δ[0] ≫ c = F ∧ IsColimitDiagram c) :
    ∃ c, simplicialJoinInl _ Δ[0] ≫ c = F' ∧ IsColimitDiagram c := by
  obtain ⟨c, h1, h2⟩ := hc
  obtain ⟨c', h1', h2', _⟩ := exists_colimitDiagram_of_areHomotopic_base
    (areHomotopic_span (rightKan_of_final F hF) (rightKan_of_final F' hF') h) c h1 h2
  exact ⟨c', h1', h2'⟩

end HigherAlgebra.Limits.Span
