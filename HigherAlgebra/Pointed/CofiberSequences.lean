module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Limits.ColimitCones
import HigherAlgebra.Limits.SpanExtensions
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import all HigherToposTheory.Chapter4.PushoutPasting

/-!
# Cofiber sequences

In a pointed quasicategory, a cofiber sequence is a pushout square with a zero vertex at 01. Sending
it to its top edge is a trivial Kan fibration onto the arrows that have a cofiber. The proof
restricts a square first to its span and then to the first leg of the span.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsPointed IsZero IsFinal IsInitial)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Pointed

open HigherAlgebra.Limits

/-- A cofiber sequence is a pushout square with a zero vertex at 01. -/
@[expose] def IsCofiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
  IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ

/-- An arrow has a cofiber if it is the top edge of a cofiber sequence. -/
@[expose] def HasCofiber {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∃ σ, IsCofiberSequence σ ∧ SSet.ι₀ ≫ σ = f

variable (C : SSet.{u})

/-- The full simplicial subset of squares on the cofiber sequences. -/
@[expose] def cofiberSequences : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).Subcomplex :=
  HigherToposTheory.fullSubcategory _ fun s =>
    IsCofiberSequence ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv s))

/-- The full simplicial subset of arrows on those that have a cofiber. -/
@[expose] def arrowsWithCofiber : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  HigherToposTheory.fullSubcategory _ fun f =>
    HasCofiber ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv f))

/-- The map that sends a cofiber sequence to its top edge. -/
@[expose] noncomputable def topEdge :
    (cofiberSequences C : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  (cofiberSequences C).ι ≫ (pre SSet.ι₀).app C

private theorem leg_top : SSet.horn₂₀.ι₀₁.{u} ≫ simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫
    horn20RightConeIsoSquare.hom = SSet.ι₀ := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₁
  all_goals rfl

private theorem leg_end :
    (simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌)
      (SSet.horn₂₀.ι₀₂.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) =
    squareShapeVertex.{u} 0 1 := by
  apply (ConcreteCategory.bijective_of_isIso (squareIsoNerve.{u}.hom.app (op ⦋0⦌))).1
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app horn20RightConeIsoSquare_hom_inl.{u} (op ⦋0⦌))
    (SSet.horn₂₀.ι₀₂.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))
  refine Eq.trans h ?_
  apply ComposableArrows.ext₀
  rfl

variable {C} [C.Quasicategory]

/-- In a pointed quasicategory every final vertex is a zero vertex. -/
theorem isZero_of_isFinal {z x : C _⦋0⦌} (hz : IsZero C z) (hx : IsFinal C x) : IsZero C x := by
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal z).2 hz.2).isTerminal_homotopyCategory
  obtain ⟨t'⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  exact ⟨(SimplicialMap.isHInitial_iff_isInitial x).1
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (t'.uniqueUpToIso t)).2
      ((SimplicialMap.isHInitial_iff_isInitial z).2 hz.1)), hx⟩

/-- In a pointed quasicategory, sending a cofiber sequence to its top edge is a trivial Kan
fibration onto the arrows that have a cofiber. -/
theorem exists_trivialKanFibrations_topEdge (hC : IsPointed C) :
    ∃ θ : (cofiberSequences C : SSet.{u}) ⟶ (arrowsWithCofiber C : SSet.{u}),
      θ ≫ (arrowsWithCofiber C).ι = topEdge C ∧ trivialKanFibrations θ := by
  let Square : SSet.{u} := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
  let E : Square.Subcomplex := HigherToposTheory.fullSubcategory Square fun s =>
    IsCofiberSequence ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv s))
  let D : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
    HigherToposTheory.fullSubcategory _ fun f =>
      HasCofiber ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv f))
  change ∃ θ : (E : SSet.{u}) ⟶ (D : SSet.{u}),
    θ ≫ D.ι = E.ι ≫ (pre SSet.ι₀).app C ∧ trivialKanFibrations θ
  let := Span.quasicategory_span.{u}
  obtain ⟨z, hz⟩ := hC
  let e := horn20RightConeIsoSquare.{u}
  let j := simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})
  -- Cones on spans with a zero vertex, and spans of this kind that have a colimit.
  let IsCone (c : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C) : Prop :=
    IsZero C ((j ≫ c).app (op ⦋0⦌) Span.legEnd) ∧ IsColimitDiagram c
  let IsBase (F : (Λ[2, 0] : SSet.{u}) ⟶ C) : Prop :=
    IsZero C (F.app (op ⦋0⦌) Span.legEnd) ∧ ∃ c, j ≫ c = F ∧ IsColimitDiagram c
  let PC : ObjectProperty
      ((ihom (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}))).obj C).HomotopyCategory :=
    fun s => IsCone ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv s))
  let PB : ObjectProperty ((ihom (Λ[2, 0] : SSet.{u})).obj C).HomotopyCategory :=
    fun s => IsBase ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv s))
  have hPC (c) :
      PC (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ C c)) ↔ IsCone c := by
    change IsCone
      ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.functionSpaceVertexEquiv _ C c)) ↔ _
    rw [Equiv.symm_apply_apply]
  have hPB (c) :
      PB (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ C c)) ↔ IsBase c := by
    change IsBase
      ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.functionSpaceVertexEquiv _ C c)) ↔ _
    rw [Equiv.symm_apply_apply]
  -- Squares and cones on spans.
  have hsq (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : IsCone (e.hom ≫ σ) ↔ IsCofiberSequence σ := by
    have h : (j ≫ e.hom ≫ σ).app (op ⦋0⦌) Span.legEnd =
        σ.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
      rw [← Category.assoc]
      exact congrArg (σ.app (op ⦋0⦌)) leg_end
    change IsZero C ((j ≫ e.hom ≫ σ).app (op ⦋0⦌) Span.legEnd) ∧ _ ↔ _
    rw [h]
    exact Iff.rfl
  have hfin (F : (Λ[2, 0] : SSet.{u}) ⟶ C) :
      IsBase F ↔ IsFinal C (F.app (op ⦋0⦌) Span.legEnd) ∧ HasCofiber (SSet.horn₂₀.ι₀₁ ≫ F) := by
    constructor
    · rintro ⟨h0, c, rfl, hc⟩
      refine ⟨h0.2, e.inv ≫ c, (hsq _).1 ?_, ?_⟩
      · rw [Iso.hom_inv_id_assoc]; exact ⟨h0, hc⟩
      · rw [← leg_top]
        change (_ ≫ j ≫ e.hom) ≫ e.inv ≫ c = _
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    · rintro ⟨h0, σ, hσ, h⟩
      have hσ' := (hsq σ).2 hσ
      refine ⟨isZero_of_isFinal hz h0,
        Span.exists_colimit_of_firstLeg_eq hσ'.1.2 h0 ?_ ⟨_, rfl, hσ'.2⟩⟩
      rw [← h, ← leg_top]
      simp only [Category.assoc]
      rfl
  have vpre {A B : SSet.{u}} (i : A ⟶ B) (s : ((ihom B).obj C) _⦋0⦌) :
      ((pre i).app C).app (op ⦋0⦌) s =
        SSet.functionSpaceVertexEquiv A C (i ≫ (SSet.functionSpaceVertexEquiv B C).symm s) := by
    rw [← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  -- The three restrictions.
  let r₁ := (pre e.hom).app C
  let r₂ := (pre j).app C
  let r₃ := (pre SSet.horn₂₀.ι₀₁.{u}).app C
  have iff₁ (s : Square _⦋0⦌) : PC (SSet.HomotopyCategory.mk (r₁.app (op ⦋0⦌) s)) ↔
      IsCofiberSequence ((SSet.functionSpaceVertexEquiv _ C).symm s) := by
    rw [show r₁.app (op ⦋0⦌) s = _ from vpre e.hom s, hPC, hsq]
  let s₁ : (E : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory _ PC : SSet.{u}) :=
    SSet.Subcomplex.lift (E.ι ≫ r₁) (range_le_fullSubcategory_of_vertices _ _ fun x =>
      (iff₁ x.1).2 ((mem_fullSubcategory_obj_zero _ _).1 x.2))
  let s₂ : (HigherToposTheory.fullSubcategory _ PC : SSet.{u}) ⟶
      (HigherToposTheory.fullSubcategory _ PB : SSet.{u}) :=
    SSet.Subcomplex.lift ((HigherToposTheory.fullSubcategory _ PC).ι ≫ r₂)
      (range_le_fullSubcategory_of_vertices _ _ fun x => by
        have hx : IsCone _ := (mem_fullSubcategory_obj_zero _ _).1 x.2
        change PB (SSet.HomotopyCategory.mk (r₂.app (op ⦋0⦌) x.1))
        rw [show r₂.app (op ⦋0⦌) x.1 = _ from vpre j x.1, hPB]
        exact ⟨hx.1, _, rfl, hx.2⟩)
  let s₃ : (HigherToposTheory.fullSubcategory _ PB : SSet.{u}) ⟶ (D : SSet.{u}) :=
    SSet.Subcomplex.lift ((HigherToposTheory.fullSubcategory _ PB).ι ≫ r₃)
      (range_le_fullSubcategory_of_vertices _ _ fun x => by
        have hx : IsBase _ := (mem_fullSubcategory_obj_zero _ _).1 x.2
        change HasCofiber ((SSet.functionSpaceVertexEquiv _ C).symm (r₃.app (op ⦋0⦌) x.1))
        rw [show r₃.app (op ⦋0⦌) x.1 = _ from vpre _ x.1, Equiv.symm_apply_apply]
        exact ((hfin _).1 hx).2)
  have h₁ : s₁ ≫ (HigherToposTheory.fullSubcategory _ PC).ι = E.ι ≫ r₁ := SSet.Subcomplex.lift_ι _ _
  have h₂ : s₂ ≫ (HigherToposTheory.fullSubcategory _ PB).ι =
    (HigherToposTheory.fullSubcategory _ PC).ι ≫ r₂ := SSet.Subcomplex.lift_ι _ _
  have h₃ : s₃ ≫ D.ι = (HigherToposTheory.fullSubcategory _ PB).ι ≫ r₃ := SSet.Subcomplex.lift_ι _ _
  have comp {A B B' : SSet.{u}} (i : A ⟶ B) (k : B ⟶ B') :
      (pre k).app C ≫ (pre i).app C = (pre (i ≫ k)).app C := by
    rw [← NatTrans.comp_app, ← pre_map]
  have : IsIso r₁ := by
    refine ⟨(pre e.inv).app C, ?_, ?_⟩
    · rw [comp, Iso.inv_hom_id, pre_id]; rfl
    · rw [comp, Iso.hom_inv_id, pre_id]; rfl
  refine ⟨s₁ ≫ s₂ ≫ s₃, ?_, trivialKanFibrations.comp_mem _ _ ?_
    (trivialKanFibrations.comp_mem _ _ ?_ ?_)⟩
  · rw [Category.assoc, Category.assoc, h₃, reassoc_of% h₂, reassoc_of% h₁, comp, comp, ← leg_top]
    simp only [Category.assoc]
    rfl
  · refine trivialKanFibrations_of_subcomplexes (r := r₁) (t := r₁) (j := 𝟙 _) (d := 𝟙 _)
      (trivialKanFibrations.of_isIso _) (by simp) (Category.comp_id _) (Category.comp_id _)
      (fun n x hx => ?_) h₁
    change x ∈ E.obj n
    rw [mem_fullSubcategory_obj] at hx ⊢
    intro v
    have h := hx v
    change PC (SSet.HomotopyCategory.mk (((ihom _).obj C).map v.op (r₁.app n x))) at h
    rw [← NatTrans.naturality_apply] at h
    exact (iff₁ _).1 h
  · refine trivialKanFibrations_colimitCones (fun c => ?_) (fun d hd => ((hPB d).1 hd).2) h₂
    rw [hPC, hPB]
    exact ⟨fun h => ⟨h.2, h.1, c, rfl, h.2⟩, fun h => ⟨h.2.1, h.1⟩⟩
  · refine Span.trivialKanFibrations_firstLeg ⟨z, hz.2⟩ (fun F => ?_) h₃
    rw [hPB, hfin]
    change _ ↔ _ ∧ HasCofiber ((SSet.functionSpaceVertexEquiv _ C).symm
      (SSet.functionSpaceVertexEquiv _ C (SSet.horn₂₀.ι₀₁ ≫ F)))
    rw [Equiv.symm_apply_apply]

end HigherAlgebra.Pointed
