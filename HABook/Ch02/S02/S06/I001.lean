module

import HASpec.Ch02.S02.S06.I001
import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import HigherToposTheory.Chapter6.GeneralizedHypercoverings
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.OvercategoryRightFibration

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

private noncomputable abbrev pointSlice {B : SSet.{u}} (b : B _⦋0⦌) :=
  leftJoinExtensions (SSet.const b : Δ[0] ⟶ B)

private noncomputable abbrev pointSliceProjection {B : SSet.{u}} (b : B _⦋0⦌) :
    pointSlice b ⟶ B := leftJoinExtensionsProjection (SSet.const b)

private noncomputable def sliceArrow {B : SSet.{u}} {b : B _⦋0⦌} (z : (pointSlice b) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ B :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    (leftJoinExtensionsSimplexEquiv (SSet.const b) ⦋0⦌ z).val

set_option backward.isDefEq.respectTransparency false in
private theorem sliceArrow_equivalence_iff_final {B : SSet.{u}} [B.Quasicategory] (b : B _⦋0⦌)
    (z : (pointSlice b) _⦋0⦌) :
    IsEquivalenceEdge (sliceArrow z) ↔ IsFinal (pointSlice b) z := by
  let p : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
  let i := simplicialOvercategoryIsoShared p
  have hz : i.hom.app (op ⦋0⦌) (i.inv.app (op ⦋0⦌) z) = z := i.inv_hom_id_app_apply (op ⦋0⦌) z
  obtain ⟨a, e, he⟩ := exists_overcategoryVertex_eq (i.inv.app (op ⦋0⦌) z)
  have hc : sliceArrow z = SSet.yonedaEquiv.symm e.edge := by
    unfold sliceArrow
    rw [← hz, ← he]
    change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ (i.hom.app (op ⦋0⦌) (overcategoryVertex e)).right = _
    let w := overcategoryVertex e
    let j := SSet.yonedaEquiv.symm w
    let adj := (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv Δ[0] (Under.mk p)
    have hw := simplicialJoinUnderRight_homEquiv_app_right (adj.symm (j ≫ i.hom))
      (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    change ((adj (adj.symm (j ≫ i.hom))).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right = _ at hw
    rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_comp, Category.id_comp,
      SSet.yonedaEquiv_comp, show SSet.yonedaEquiv j = w from Equiv.apply_symm_apply _ _,
      Equiv.symm_apply_apply, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at hw
    change ((i.hom.app (op ⦋0⦌) w)).right = (adj.symm (j ≫ i.hom)).right at hw
    rw [simplicialOvercategoryIsoShared_homEquiv p j, ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex] at hw
    rw [hw]
    change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
        SSet.yonedaEquiv.symm e.edge = _
    exact Iso.inv_hom_id_assoc _ _
  rw [hc, EdgeClass.isEquivalenceEdge_edge_iff]
  refine (isFinal_overcategoryVertex_iff e).symm.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [he] at h
    exact hz ▸ IsFinal.map_iso h i
  · exact he ▸ IsFinal.map_iso h i.symm

private noncomputable abbrev finalPart (B : SSet.{u}) := fullSubcategory B (stronglyFinal B)

set_option backward.isDefEq.respectTransparency false in
private theorem choices_contractible {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (Φ : A ⟶ B) (hΦ : categoricalEquivalences Φ) (b : B _⦋0⦌) :
    let E := fullSubcategory (pointSlice b) fun z ↦
      IsEquivalenceEdge (sliceArrow (HomotopyCategory.objEquiv z))
    let P := pullback Φ (E.ι ≫ pointSliceProjection b)
    P.KanComplex ∧ HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from P) := by
  dsimp only
  have hEq : (fun z : (pointSlice b).HomotopyCategory ↦
      IsEquivalenceEdge (sliceArrow (HomotopyCategory.objEquiv z))) = stronglyFinal (pointSlice b) :=
    funext fun z ↦ propext ((sliceArrow_equivalence_iff_final b _).trans
      (stronglyFinal_iff_isFinal z).symm)
  rw [hEq]
  let D := pointSlice b
  let E := finalPart D
  let t : D ⟶ B := pointSliceProjection b
  let g : (E : SSet.{u}) ⟶ B := E.ι ≫ t
  have ht : quasicategoryIsofibrations t := quasicategoryIsofibrations_of_isRightFibration
    ((isRightFibration_iff_rightFibrations _).2 (rightFibrations_leftJoinExtensionsProjection _))
  let : InnerFibration t := ((quasicategoryIsofibrations_iff _).1 ht).1
  let : D.Quasicategory := quasicategory_of_innerFibration t
  let v := (simplicialOvercategoryIsoShared (SSet.const b : Δ[0] ⟶ B)).hom.app
    (op ⦋0⦌) (overcategoryVertex (Edge.id b))
  have hid : IsIso (HomotopyCategory.homMk (Edge.id b)) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have hv : IsFinal D v :=
    ((isFinal_overcategoryVertex_iff (Edge.id b)).2 hid).map_iso (simplicialOvercategoryIsoShared _)
  obtain ⟨hEK, hET⟩ := fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk v, (stronglyFinal_iff_isFinal _).2 hv⟩
  let : (E : SSet.{u}).KanComplex := hEK
  let : (stronglyFinal D).IsClosedUnderIsomorphisms :=
    { of_iso := fun {x y} i hx ↦
        (stronglyFinal_iff_isFinal y).2
          (isFinal_of_nonempty_iso ((stronglyFinal_iff_isFinal x).1 hx) ⟨i⟩) }
  have hg : quasicategoryIsofibrations g :=
    quasicategoryIsofibrations.comp_mem _ _ (quasicategoryIsofibrations_fullSubcategory_ι _) ht
  let P := pullback Φ g
  let q := pullback.snd Φ g
  let sq := IsPullback.of_hasPullback Φ g
  have hq : categoricalEquivalences q :=
    categoricalEquivalences_of_pullbackMap sq (IsPullback.id_vert g) hg hg
      ((Category.comp_id _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      hΦ (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
      sq.w.symm (Category.comp_id _).symm
  let : P.Quasicategory := (quasicategory_and_isofibration_of_isPullback sq.flip hg).1
  have hPK : P.KanComplex := (categoricalEquivalences_iff_kanComplex_and_isIso q).1 hq |>.1
  let : P.KanComplex := hPK
  refine ⟨hPK, ?_⟩
  let η : (E : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let tIso := stdSimplex.isTerminalObj₀.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
  have hη : η ≫ tIso.hom = terminal.from _ := terminal.hom_ext _ _
  have hηe : categoricalEquivalences η :=
    categoricalEquivalences.of_postcomp η tIso.hom (categoricalEquivalences.of_isIso _)
      (hη.symm ▸ categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hET))
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  apply (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from P) (q ≫ η)]
  exact categoricalEquivalences.comp_mem _ _ hq hηe
