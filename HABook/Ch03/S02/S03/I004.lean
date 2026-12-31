module

public import HASpec.Ch03.S02.S03.I004
import HABook.Ch03.S02.S03.I007
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Limits.ColimitPreservation
import all HigherAlgebra.Operad.CompatibleLocalization
import HigherAlgebra.Operad.MultimorphismSpace
import HigherToposTheory.Chapter5.LiteralAccessibleProducts
import HigherToposTheory.Chapter5.SiftedSimplicialSets
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter4.CofinalKanComplex

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite SSet
open HigherAlgebra (FinitePointed)
open HigherAlgebra.Operad (IsDirectSum IsInfinityOperad categoricalEquivalences_of_isEdgeTransport)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Quasicategory (EdgeOver IsEdgeTransport exists_compStruct exists_isEdgeTransport
  nonempty_compStruct_iff quasicategory_strictFiber)
open HigherToposTheory (IsAccessibleQuasicategory IsCocartesianFibration
  IsKappaFiltered isIndAccessible_iff quasicategory_pi_of_factors)
open CartesianMonoidalCategory (lift snd)
open HigherAlgebra.Limits (HasColimitsOfShape PreservesColimitsOfShape)
open HigherToposTheory.AccessibleFunctorsDefinition (IsAccessibleFunctor)
open HigherToposTheory.EssentiallySmallInfinityCategories (IsEssentiallySmall isEssentiallySmall_iff_isEssentiallySmallQuasicategory)
open HigherToposTheory.AccessibleProducts (isAccessibleQuasicategory_pi)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HABook

variable {O C : SSet.{u + 1}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u + 1}} {p : C ⟶ O}

/-- The inert projections identify the fiber over an object with a finite product of unary
fibers. Accessibility of the unary fibers therefore implies accessibility of this fiber. -/
private theorem accessibleFiberOfUnary (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hpr : IsInfinityOperad (p ≫ r))
    (N : FinitePointed.{u + 1}) (T : O _⦋0⦌) (hT : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ N)
    (hUnary : ∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsAccessibleQuasicategory.{u, u + 1} (strictFiber p X)) :
    IsAccessibleQuasicategory.{u, u + 1} (strictFiber p T) := by
  obtain ⟨T', g, _, hSum⟩ := hr.1.exists_isDirectSum hT
  choose F hTransport using fun i ↦ exists_isEdgeTransport hp (g i)
  have hF := hr.categoricalEquivalences_lift hp hpr hSum hTransport
  let : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : (strictFiber p T).Quasicategory := quasicategory_strictFiber T
  let : (∏ᶜ fun i ↦ strictFiber p (T' i)).Quasicategory :=
    quasicategory_pi_of_factors fun i ↦ quasicategory_strictFiber (T' i)
  have hProduct := isAccessibleQuasicategory_pi (C := fun i ↦ strictFiber p (T' i))
    fun i ↦ hUnary (T' i) (hSum.2 i).1.target
  obtain ⟨G, hFG, hGF⟩ := (categoricalEquivalences_iff_exists_inverse (Pi.lift F)).1 hF
  exact hProduct.of_categoricalEquivalences
    ((categoricalEquivalences_iff_exists_inverse G).2 ⟨Pi.lift F, hGF, hFG⟩)

private abbrev induced {T U : O _⦋0⦌} (f : Edge T U)
    (F : strictFiber p T ⟶ strictFiber p U) : Prop :=
  ∃ H : strictFiber p T ⊗ Δ[1] ⟶ C,
    ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge ∧
        ∀ c : (strictFiber p T) _⦋0⦌,
          HigherToposTheory.IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)

private abbrev tensor {I : Type (u + 1)} {T U : O _⦋0⦌} {T' : I → O _⦋0⦌}
    (g : ∀ i, Edge T (T' i)) (f : Edge T U)
    (G : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U) : Prop :=
  ∃ (F : ∀ i, strictFiber p T ⟶ strictFiber p (T' i)) (L : strictFiber p T ⟶ strictFiber p U),
    (∀ i, induced (g i) (F i)) ∧ induced f L ∧ HigherToposTheory.AreHomotopic (Pi.lift F ≫ G) L

private noncomputable abbrev unarySlice {N : FinitePointed.{u + 1}}
    (T' : ULift.{u + 1} (Fin N.arity) → O _⦋0⦌)
    (i : ULift.{u + 1} (Fin N.arity)) (x : ∀ j, (strictFiber p (T' j)) _⦋0⦌) :
    strictFiber p (T' i) ⟶ ∏ᶜ fun j ↦ strictFiber p (T' j) :=
  Pi.lift fun j ↦
    if h : j = i then eqToHom (congrArg (fun k ↦ strictFiber p (T' k)) h.symm)
    else SSet.const (x j)

private abbrev compatibleAt (r : O ⟶ FinitePointed.nerve.{u + 1}) (p : C ⟶ O)
    (K : SSet.{u + 1}) : Prop :=
  (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
    HasColimitsOfShape K (strictFiber p X)) ∧
  ∀ (N : FinitePointed.{u + 1}) (T' : ULift.{u + 1} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
    (g : ∀ i, Edge T (T' i)) (f : Edge T U) (G : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U),
    IsDirectSum r T' T g → EdgeOver r f (FinitePointed.allToOne N) → tensor g f G →
      ∀ (i : ULift.{u + 1} (Fin N.arity)) (x : ∀ j, (strictFiber p (T' j)) _⦋0⦌),
        PreservesColimitsOfShape K (unarySlice T' i x ≫ G)

private abbrev transportsAccessible (p : C ⟶ O) : Prop :=
  ∀ (X Y : O _⦋0⦌) (f : Edge X Y) (F : strictFiber p X ⟶ strictFiber p Y),
    induced f F → IsAccessibleFunctor.{u} F

private abbrev eventuallyCompatible (r : O ⟶ FinitePointed.nerve.{u + 1}) (p : C ⟶ O) : Prop :=
  ∃ κ₀ : Cardinal.{u}, κ₀.IsRegular ∧
    ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
      ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ → compatibleAt r p K

omit [O.Quasicategory] [C.Quasicategory] in
private theorem induced_iff {T U : O _⦋0⦌} (f : Edge T U)
    (F : strictFiber p T ⟶ strictFiber p U) :
    induced f F ↔ ∃ H, IsEdgeTransport p f F H :=
  ⟨fun ⟨H, h₀, h₁, ho, hc⟩ ↦ ⟨H, h₀, h₁, ho, hc⟩,
    fun ⟨H, h₀, h₁, ho, hc⟩ ↦ ⟨H, h₀, h₁, ho, hc⟩⟩

/-- For a filtered shape, preservation by all edge transports implies the separate
preservation required by the compatibility condition, once the fibers have the colimits. -/
private theorem compatibleAt_of_preservesTransport (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hpr : IsInfinityOperad (p ≫ r))
    {κ : Cardinal.{u}} {K : SSet.{u + 1}} (hK : IsKappaFiltered K κ)
    (hCol : ∀ X : O _⦋0⦌, HasColimitsOfShape K (strictFiber p X))
    (hPres : ∀ (X Y : O _⦋0⦌) (f : Edge X Y) (F : strictFiber p X ⟶ strictFiber p Y),
      induced f F → PreservesColimitsOfShape K F) : compatibleAt r p K := by
  refine ⟨fun X _ ↦ hCol X, ?_⟩
  intro N T' T U g f G hSum _ hTensor i x
  obtain ⟨F, L, hF, hL, hGL⟩ := hTensor
  let : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : (strictFiber p T).Quasicategory := quasicategory_strictFiber T
  let : (strictFiber p U).Quasicategory := quasicategory_strictFiber U
  let : (∏ᶜ fun j ↦ strictFiber p (T' j)).Quasicategory :=
    quasicategory_pi_of_factors fun j ↦ quasicategory_strictFiber (T' j)
  have hΦ := hr.categoricalEquivalences_lift hp hpr hSum fun j ↦ (induced_iff _ _).1 (hF j)
  obtain ⟨E, hΦE, hEΦ⟩ := (categoricalEquivalences_iff_exists_inverse (Pi.lift F)).1 hΦ
  have hE : categoricalEquivalences E :=
    (categoricalEquivalences_iff_exists_inverse E).2 ⟨Pi.lift F, hEΦ, hΦE⟩
  have hGL' : PreservesColimitsOfShape K (Pi.lift F ≫ G) :=
    (hPres _ _ f L hL).of_areHomotopic hGL.symm
  have hEG : HigherToposTheory.AreHomotopic (E ≫ (Pi.lift F ≫ G)) G := by
    have hInv := (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hEΦ
    simpa only [Category.assoc, Category.id_comp] using hInv.comp_right G
  have hG : PreservesColimitsOfShape K G :=
    ((PreservesColimitsOfShape.of_categoricalEquivalences hE).comp hGL').of_areHomotopic hEG
  apply PreservesColimitsOfShape.comp _ hG
  intro c hc
  apply (HigherToposTheory.isColimitDiagram_pi_iff _).2
  intro j
  rw [Category.assoc, show unarySlice T' i x ≫ Pi.π _ j = _ from Pi.lift_comp_π _ _]
  by_cases h : j = i
  · subst j
    simpa only [dite_eq_left rfl, eqToHom_refl, Category.comp_id] using hc
  · let : (strictFiber p (T' j)).Quasicategory := quasicategory_strictFiber (T' j)
    rw [dite_eq_right h, SSet.comp_const]
    exact HigherToposTheory.isColimitDiagram_const_of_isWeaklyContractible
      hK.isWeaklyContractible (x j)

/-- A common regular bound for fiber colimits and their preservation by transports.
It suffices to bound the ranks of transports along edges of a small model of the base. -/
private theorem exists_uniformTransportBound (hp : IsCocartesianFibration p)
    (hO : IsEssentiallySmall.{u, u + 1} O) (hTransport : transportsAccessible p) :
    ∃ κ₀ : Cardinal.{u}, κ₀.IsRegular ∧
      ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
        ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
          (∀ X : O _⦋0⦌, HasColimitsOfShape K (strictFiber p X)) ∧
          ∀ (X Y : O _⦋0⦌) (f : Edge X Y) (F : strictFiber p X ⟶ strictFiber p Y),
            induced f F → PreservesColimitsOfShape K F := by
  classical
  obtain ⟨Q, hQsmall, hQ, j, hj⟩ :=
    (isEssentiallySmall_iff_isEssentiallySmallQuasicategory O).1 hO
  let : Q.Quasicategory := hQ
  let : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let qFiber (X : O _⦋0⦌) : (strictFiber p X).Quasicategory := quasicategory_strictFiber X
  have hj' := HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    j hj
  let : (mapHomotopyCategory j).IsEquivalence := hj'.isEquivalence_mapHomotopyCategory
  -- Index transports by the 1-simplices of the small model, with their endpoints.
  let I := Σ x : Q _⦋0⦌, Σ y : Q _⦋0⦌, Edge x y
  let : Small.{u} (Q _⦋1⦌) := hQsmall _
  let : Small.{u} I := small_of_injective (f := fun e : I ↦ e.2.2.edge) (by
    rintro ⟨x, y, ⟨e, hx, hy⟩⟩ ⟨x', y', ⟨e', hx', hy'⟩⟩ he
    change e = e' at he
    subst e'
    subst x
    subst y
    subst x'
    subst y'
    rfl)
  choose G H hG using fun e : I ↦ exists_isEdgeTransport hp (e.2.2.map j)
  choose rank _ hRank using fun e : I ↦
    (hTransport _ _ _ (G e) ((induced_iff _ _).2 ⟨H e, hG e⟩)).forall_of_le
  let μ : Cardinal.{u} := max Cardinal.aleph0 (⨆ e : I, rank e)
  let κ₀ := Order.succ μ
  refine ⟨κ₀, Cardinal.isRegular_succ (le_max_left _ _), ?_⟩
  intro κ hκ hκ₀ K _ hK
  have hContinuous (e : I) : HigherToposTheory.IsSmallKappaContinuous.{u + 1, u, u} (G e) κ :=
    hRank e κ hκ (((le_ciSup Cardinal.bddAbove_of_small e).trans (le_max_right _ _)).trans
      ((Order.le_succ μ).trans hκ₀))
  have hRepresented (X : O _⦋0⦌) :
      ∃ x : Q _⦋0⦌, ∃ a : Edge (j.app (op ⦋0⦌) x) X, Nonempty a.InvStruct := by
    obtain ⟨x, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory j) (mk X)
    induction x using HomotopyCategory.rec with
    | mk x =>
      obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom i.hom
      have : IsIso (homMk a) := ha ▸ inferInstanceAs (IsIso i.hom)
      exact ⟨x, a, (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct a).1 ‹_›⟩
  constructor
  · intro X
    obtain ⟨x, a, ⟨ha⟩⟩ := hRepresented X
    obtain ⟨A, HA, hA⟩ := exists_isEdgeTransport hp ha.inv
    have hEq := categoricalEquivalences_of_isEdgeTransport hp ha.invStructInv ⟨HA, hA⟩
    let : (strictFiber p X).Quasicategory := qFiber X
    let : (strictFiber p (j.app (op ⦋0⦌) x)).Quasicategory := qFiber _
    exact HasColimitsOfShape.of_categoricalEquivalences hEq
      ((hContinuous ⟨x, x, Edge.id x⟩).domain.exists_colimit hK)
  · intro X Y f F hF
    obtain ⟨x, a, ⟨ha⟩⟩ := hRepresented X
    obtain ⟨y, b, ⟨hb⟩⟩ := hRepresented Y
    obtain ⟨A, HA, hA⟩ := exists_isEdgeTransport hp a
    obtain ⟨B, HB, hB⟩ := exists_isEdgeTransport hp hb.inv
    obtain ⟨HF, hF'⟩ := (induced_iff f F).1 hF
    obtain ⟨d, ⟨τ⟩⟩ := exists_compStruct a f
    -- Fullness represents the composite between the chosen model vertices by an edge of Q.
    let ψ : mk x ⟶ mk y := (mapHomotopyCategory j).preimage (homMk d ≫ homMk hb.inv)
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom ψ
    have hMap : homMk d ≫ homMk hb.inv = homMk (e.map j) := by
      rw [← mapHomotopyCategory_map_homMk, he]
      exact ((mapHomotopyCategory j).map_preimage (X := mk x) (Y := mk y)
        (homMk d ≫ homMk hb.inv)).symm
    obtain ⟨σ⟩ := nonempty_compStruct_iff.2 hMap
    obtain ⟨_, hAF⟩ := hA.exists_comp τ hF'
    obtain ⟨_, hAFB⟩ := hAF.exists_comp σ hB
    let : (strictFiber p X).Quasicategory := qFiber X
    let : (strictFiber p Y).Quasicategory := qFiber Y
    let : (strictFiber p (j.app (op ⦋0⦌) x)).Quasicategory := qFiber _
    let : (strictFiber p (j.app (op ⦋0⦌) y)).Quasicategory := qFiber _
    have hSelected : PreservesColimitsOfShape K (G ⟨x, y, e⟩) :=
      (hContinuous ⟨x, y, e⟩).preserves_colimit hK
    have hAll : PreservesColimitsOfShape K ((A ≫ F) ≫ B) :=
      hSelected.of_areHomotopic ((hG ⟨x, y, e⟩).areHomotopic hp hAFB)
    -- The endpoint transports are equivalences, so they may be cancelled.
    have hEqA := categoricalEquivalences_of_isEdgeTransport hp ha ⟨HA, hA⟩
    have hEqB := categoricalEquivalences_of_isEdgeTransport hp hb.invStructInv ⟨HB, hB⟩
    obtain ⟨A', hAA', hA'A⟩ := (categoricalEquivalences_iff_exists_inverse A).1 hEqA
    have hEqA' := (categoricalEquivalences_iff_exists_inverse A').2 ⟨A, hA'A, hAA'⟩
    have hAssoc : HigherToposTheory.AreHomotopic (A' ≫ (A ≫ F) ≫ B) (F ≫ B) := by
      have hInv := (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hA'A
      simpa only [Category.assoc, Category.id_comp] using hInv.comp_right (F ≫ B)
    have hPost : PreservesColimitsOfShape K (F ≫ B) :=
      ((PreservesColimitsOfShape.of_categoricalEquivalences hEqA').comp hAll).of_areHomotopic hAssoc
    intro c hc
    exact (HigherToposTheory.isColimitDiagram_comp_iff_of_categoricalEquivalences
      hEqB (c ≫ F)).1 (by simpa only [Category.assoc] using hPost c hc)

/-- Higher Algebra, Lemma 3.2.3.4. -/
public theorem accessibleOperadFibration : HASpec.accessibleOperadFibration.{u} := by
  intro O C _ _ r p hr hO hp
  change IsInfinityOperad r at hr
  change IsCocartesianFibration p ∧ IsInfinityOperad (p ≫ r) at hp
  change
    ((∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
          IsAccessibleQuasicategory.{u, u + 1} (strictFiber p X)) ∧ eventuallyCompatible r p) ↔
      ((∀ X : O _⦋0⦌, IsAccessibleQuasicategory.{u, u + 1} (strictFiber p X)) ∧
        transportsAccessible p)
  constructor
  · rintro ⟨hUnary, hCompat⟩
    have hAcc (X : O _⦋0⦌) : IsAccessibleQuasicategory.{u, u + 1} (strictFiber p X) := by
      let N := (r.app (op ⦋0⦌) X).obj 0
      exact accessibleFiberOfUnary hr hp.1 hp.2 N X (ComposableArrows.ext₀ rfl) hUnary
    refine ⟨hAcc, ?_⟩
    intro X Y f F hF
    let : InnerFibration p :=
      ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp.1).1
    let : (strictFiber p Y).Quasicategory := quasicategory_strictFiber Y
    obtain ⟨κ₀, hκ₀, hK⟩ := hCompat
    let : (strictFiber p X).Quasicategory := quasicategory_strictFiber X
    obtain ⟨μ, hμ⟩ :=
      HigherToposTheory.AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2
        (isIndAccessible_iff.2 (hAcc X))
    have hMax : (max μ κ₀).IsRegular := by
      rcases le_total μ κ₀ with h | h
      · simpa only [max_eq_right h] using hκ₀
      · simpa only [max_eq_left h] using hμ.2.1
    refine HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.of_preserves_colimits
      hμ hMax (le_max_left _ _) (F := F) ?_
    intro K _ hFilt c hc
    exact siftedColimitPreservationOfOperadicTransports.{u + 1} O C r p hr hp.1 hp.2
      K hFilt.isSifted (hK _ hMax (le_max_right _ _) K hFilt) X Y f F hF c hc
  · rintro ⟨hFiber, hTransport⟩
    obtain ⟨κ₀, hκ₀, hBound⟩ := exists_uniformTransportBound hp.1 hO hTransport
    refine ⟨fun X _ ↦ hFiber X, κ₀, hκ₀, ?_⟩
    intro κ hκ hle K _ hK
    obtain ⟨hCol, hPres⟩ := hBound κ hκ hle K hK
    exact compatibleAt_of_preservesTransport hr hp.1 hp.2 hK hCol hPres

end HABook
