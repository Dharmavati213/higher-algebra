module

public import HASpec.Ch01.S04.S02.I014
import HigherAlgebra.Excision.ExcisiveSuspensionComparison
import HigherAlgebra.Limits.ConeComparison
import HigherAlgebra.Limits.SquareReplacement
import HigherAlgebra.Pointed.InitialFinal
import HigherToposTheory.Chapter4.FiniteColimits
import LeanFormalizations.Quasicategories.SuspensionLoopSquares

/-!
# Higher Algebra, Corollary 1.4.2.14 (pp. 143–144)

By restricting HA Proposition 1.4.2.13 to stable quasicategories, a functor
`F : C ⟶ D` between stable quasicategories is exact if and only if it carries
zero objects to zero objects and, for every `X`, the canonical comparison from
the suspension of `F(X)` to `F(Σ X)` is an equivalence.

The suspension comparison detects whether the image of a suspension square
is a pushout. Stability turns this into the pullback test for excision
used in Proposition 1.4.2.13.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
  (IsStableQuasicategory IsZero squareCoconeEquiv suspensionSpan suspensionSpan_legs
   isPushoutSquare_iff_isColimitCocone)
open HigherAlgebra.Excision HigherAlgebra.Limits HigherAlgebra.Pointed
open scoped Simplicial

universe u

namespace HABook

private theorem isPullbackSquare_iff_isPushoutSquare_of_stable {A : SSet.{u}}
    (hA : IsStableQuasicategory A) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) :
    IsPullbackSquare σ ↔ IsPushoutSquare σ :=
  (squareComparison σ).1.trans
    ((hA.isPullbackSquare_iff_isPushoutSquare _).trans (squareComparison σ).2.1.symm)

private theorem yonedaEquiv_symm_vertex {A : SSet.{u}} (e : A _⦋1⦌) :
    (SSet.yonedaEquiv.symm e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = A.δ 1 e ∧
    (SSet.yonedaEquiv.symm e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = A.δ 0 e := by
  have h1 := stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e) (1 : Fin 2)
  have h0 := stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e) (0 : Fin 2)
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at h1 h0
  refine ⟨Eq.trans (congrArg _ ?_) h1, Eq.trans (congrArg _ ?_) h0⟩
  · exact stdSimplex.obj₀Equiv.injective rfl
  · exact stdSimplex.obj₀Equiv.injective rfl

private theorem exists_suspensionSquare_of_stable {C : SSet.{u}}
    (hC : IsStableQuasicategory C) (X : C _⦋0⦌) :
    ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      τ.app (op ⦋0⦌) (squareShapeVertex 0 0) = X ∧
      (IsZero C (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        IsZero C (τ.app (op ⦋0⦌) (squareShapeVertex 0 1))) ∧
      IsPushoutSquare τ := by
  obtain ⟨z, hz⟩ := hC.pointed
  obtain ⟨e, he₁, he₀, c, ⟨_, hc⟩, _⟩ := hC.exists_suspensionSquare hz X
  let s := (squareCoconeEquiv C).symm ⟨suspensionSpan e, c⟩
  let τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := horn22LeftConeIsoSquare.inv ≫ s
  have hs : (horn22LeftConeIsoSquare.hom ≫ τ :
      LeanFormalizations.Quasicategories.CoherentSquare C) = s :=
    Iso.hom_inv_id_assoc _ _
  have hspan : (squareCoconeEquiv C (horn22LeftConeIsoSquare.hom ≫ τ)).1 = suspensionSpan e :=
    (congrArg (fun q => (squareCoconeEquiv C q).1) hs).trans
      (congrArg Sigma.fst ((squareCoconeEquiv C).apply_symm_apply ⟨suspensionSpan e, c⟩))
  have htop : StronglySaturatedClasses.squareTopEdge τ = SSet.yonedaEquiv.symm e :=
    (HigherAlgebra.Limits.squareTopEdge τ).symm.trans
      ((congrArg (horn₂₀.ι₀₁ ≫ ·) hspan).trans (suspensionSpan_legs e).1)
  obtain ⟨hv0, hv1⟩ := yonedaEquiv_symm_vertex e
  have h00 : τ.app (op ⦋0⦌) (squareShapeVertex 0 0) = X := by
    change (StronglySaturatedClasses.squareTopEdge τ).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = X
    rw [htop, hv0, he₁]
  have h10 : τ.app (op ⦋0⦌) (squareShapeVertex 1 0) = z := by
    change (StronglySaturatedClasses.squareTopEdge τ).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) = z
    rw [htop, hv1, he₀]
  have h01 : τ.app (op ⦋0⦌) (squareShapeVertex 0 1) = z := by
    refine (squareComparison τ).2.2.2.symm.trans ?_
    refine (ConcreteCategory.congr_hom (congr_app hspan (op ⦋0⦌)) _).trans ?_
    change (horn₂₀.ι₀₂ ≫ suspensionSpan e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = z
    rw [(suspensionSpan_legs e).2, hv1, he₀]
  refine ⟨τ, h00, ⟨h10 ▸ hz, h01 ▸ hz⟩, (squareComparison τ).2.1.mpr ?_⟩
  exact hs.symm ▸ (isPushoutSquare_iff_isColimitCocone (suspensionSpan e) c).mpr hc

private theorem exists_colimit_span_of_stable {D : SSet.{u}}
    (hD : IsStableQuasicategory D) (p : (Λ[2, 0] : SSet.{u}) ⟶ D) :
    ∃ l, IsInfinityColimit p l := by
  obtain ⟨c, hc⟩ := hD.hasPushouts p
  let l := (simplicialUndercategoryIsoShared p).inv.app (op ⦋0⦌) c
  refine ⟨l, (isInfinityColimit_iff_isColimitCocone p l).mpr ?_⟩
  have heq : (simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) l = c :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialUndercategoryIsoShared p).inv_hom_id (op ⦋0⦌)) c
  rwa [heq]

private theorem exists_limit_cospan_of_stable {D : SSet.{u}}
    (hD : IsStableQuasicategory D) (p : (Λ[2, 2] : SSet.{u}) ⟶ D) :
    ∃ l, IsInfinityLimit p l := by
  obtain ⟨c, hc⟩ := hD.hasPullbacks p
  let l := (simplicialOvercategoryIsoShared p).inv.app (op ⦋0⦌) c
  refine ⟨l, (isInfinityLimit_iff_isLimitCone p l).mpr ?_⟩
  have heq : (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) l = c :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialOvercategoryIsoShared p).inv_hom_id (op ⦋0⦌)) c
  rwa [heq]

private theorem isReduced_of_preservesZero {C D : SSet.{u}} [C.Quasicategory]
    (hC : IsStableQuasicategory C) (F : C ⟶ D)
    (hF : ∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)) :
    IsReduced F := by
  obtain ⟨z, hz⟩ := hC.pointed
  intro x hx
  obtain ⟨e, he₁, he₀⟩ := hz.2.exists_hom x
  exact (hF x (isZero_final_of_final_to_initial hz.1 hx e he₁ he₀)).2

/-- Unconditional forward direction of HA Corollary 1.4.2.14: an exact functor
between stable quasicategories preserves zero objects and induces equivalences
`Σ_D F(X) → F(Σ_C X)` for all objects, suspension squares, colimits, and
comparison edges. -/
private theorem exact_imp_suspensionComparison
    (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory]
    (hC : IsStableQuasicategory C) (hD : IsStableQuasicategory D) (F : C ⟶ D) :
    let vertex {A : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) (i j : Fin 2) :=
      σ.app (op ⦋0⦌) (squareShapeVertex i j)
    let FiberSequence {A : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) : Prop :=
      IsZero A (vertex σ 0 1) ∧ IsPullbackSquare σ
    let PreservesZero {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
      ∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)
    let Exact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
      PreservesZero F ∧ ∀ σ, FiberSequence σ → FiberSequence (σ ≫ F)
    let ZeroCorners {A : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) : Prop :=
      IsZero A (vertex σ 1 0) ∧ IsZero A (vertex σ 0 1)
    Exact F → PreservesZero F ∧ ∀ X : C _⦋0⦌,
      let Susp (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
        vertex τ 0 0 = X ∧ ZeroCorners τ ∧ IsPushoutSquare τ
      (∃ τ, Susp τ) ∧ ∀ τ, Susp τ →
        let q := horn20RightConeIsoSquare.hom ≫ τ ≫ F
        let p := simplicialJoinInl _ Δ[0] ≫ q
        let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
        let π := simplicialUndercategoryProjection p
        ZeroCorners (τ ≫ F) ∧ π.app (op ⦋0⦌) c = F.app (op ⦋0⦌) (vertex τ 1 1) ∧
        (∃ l, IsInfinityColimit p l) ∧ ∀ l, IsInfinityColimit p l →
          Nonempty (Edge l c) ∧ ∀ e : Edge l c, IsIso (homMk (e.map π)) := by
  intro vertex FiberSequence PreservesZero Exact ZeroCorners ⟨hzero, hfib⟩
  refine ⟨hzero, fun X => ⟨exists_suspensionSquare_of_stable hC X, ?_⟩⟩
  intro τ ⟨_, ⟨h10, h01⟩, hpo⟩ q p c π
  have hpb : IsPullbackSquare τ := (isPullbackSquare_iff_isPushoutSquare_of_stable hC τ).mpr hpo
  have hpoF : IsPushoutSquare (τ ≫ F) :=
    (isPullbackSquare_iff_isPushoutSquare_of_stable hD (τ ≫ F)).mp (hfib τ ⟨h01, hpb⟩).2
  refine ⟨⟨hzero _ h10, hzero _ h01⟩, squareCocone_projection (τ ≫ F),
    exists_colimit_span_of_stable hD p, fun l hl => ⟨exists_colimitComparison_edge c hl, ?_⟩⟩
  intro e
  refine (isIso_colimitComparison_iff hl e).mpr ?_
  rw [isInfinityColimit_iff_isColimitDiagram]
  dsimp only [c]
  rw [Equiv.apply_symm_apply]
  exact hpoF

/-- Higher Algebra, Corollary 1.4.2.14 (pp. 143–144). Exactness of a functor between
stable quasicategories is equivalent to preserving zero objects and inducing
equivalences on the canonical suspension comparisons. -/
public theorem exactIffSuspensionComparison : HASpec.exactIffSuspensionComparison.{u} := by
  intro C D _ _ hC hD F
  refine ⟨exact_imp_suspensionComparison C D hC hD F, ?_⟩
  rintro ⟨hzero, hsusp⟩
  have hpush : AdmitsPushouts C :=
    (admitsPushouts_iff_exists_isInfinityColimit C).2 (exists_colimit_span_of_stable hC)
  have hpull : AdmitsPullbacks D := by
    intro p
    obtain ⟨l, hl⟩ := exists_limit_cospan_of_stable hD p
    exact ⟨(simplicialOvercategoryVertexEquiv p l).val,
      (simplicialOvercategoryVertexEquiv p l).property,
      (isInfinityLimit_iff_isLimitDiagram p l).1 hl⟩
  have hexc : IsExcisive F := by
    apply (isExcisive_iff_isPullbackSquare_suspension hC.pointed hpush hD.pointed hpull
      (isReduced_of_preservesZero hC F hzero)).2
    intro σ h10 h01 hpo
    obtain ⟨_, _, ⟨l, hl⟩, hcomp⟩ := (hsusp (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))).2
      σ ⟨rfl, ⟨h10, h01⟩, hpo⟩
    obtain ⟨⟨e⟩, hiso⟩ := hcomp l hl
    have hc := (isIso_colimitComparison_iff hl e).1 (hiso e)
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply] at hc
    exact (isPullbackSquare_iff_isPushoutSquare_of_stable hD (σ ≫ F)).2 hc
  refine ⟨hzero, fun σ ⟨h01, hpb⟩ => ⟨hzero _ h01, ?_⟩⟩
  exact hexc σ ((isPullbackSquare_iff_isPushoutSquare_of_stable hC σ).1 hpb)

end HABook
