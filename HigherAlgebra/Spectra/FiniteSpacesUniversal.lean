module

public import HigherAlgebra.FiniteSpaces.Defs
public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.RightExact
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.ColimitClosure
import HigherToposTheory.Chapter5.FreeCocompletionProperty
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.FullSubcategoryCocompletion
import all HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.PresheafProductTopoi
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Universal property of finite spaces

Higher Algebra, Remark 1.4.2.6 (p. 141). The category `finiteSpaces.{u}` is the closure of the
one-point space in `spaces.{u}` under finite colimits. Evaluating presheaves on `Δ[0]` at the
unique vertex gives an isomorphism `printedPresheaves Δ[0] ≅ spaces.{u}` carrying the representable
presheaf to a final space, hence identifying `generatedPresheafObjects` with `IsFiniteSpace`.
Transferring `isFreeCocompletion_generatedYoneda` along this isomorphism shows that evaluation at
the generating point restricts to a categorical equivalence from right exact functors on finite
spaces to any quasicategory admitting finite colimits.

We also record the existence of a pointed zero-sphere representative in `pointedFiniteSpaces.{u}`.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Spectra

private theorem hom_ext_ulift_point_op {T : SSet.{u + 1}}
    (f g : T ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}).op) : f = g := by
  ext n x
  exact ULift.ext (stdSimplex.ext _ _ fun _ => Fin.ext (by omega))

private theorem hom_ext_ulift_point {T : SSet.{u + 1}}
    (f g : T ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u})) : f = g := by
  ext n x
  exact ULift.ext (stdSimplex.ext _ _ fun _ => Fin.ext (by omega))

private theorem isFinal_stdSimplex_zero :
    IsFinal (Δ[0] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0) := by
  let pt := Discrete PUnit.{u + 1}
  let e : (Δ[0] : SSet.{u}) ≅ nerve pt :=
    { hom := SSet.const (nerveEquiv.symm ⟨PUnit.unit⟩)
      inv := stdSimplex.isTerminalObj₀.from _
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by ext n x }
  have : IsIso e.hom := e.isIso_hom
  have hf : IsFinal (nerve pt) (e.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
    (isFinal_nerve_iff_nonempty_isTerminal _).mpr ⟨Limits.IsTerminal.ofUniqueHom
      (fun _ => eqToHom (Subsingleton.elim _ _)) fun _ _ => Subsingleton.elim _ _⟩
  exact (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso e.hom) _).mpr hf

private theorem isClosedUnderIso_colimitClosure {W : SSet.{u + 1}} [W.Quasicategory]
    (𝒦 : ObjectProperty SSet.{u + 1}) {C : SSet.{u + 1}} (j : C ⟶ W) :
    (colimitClosure 𝒦 j).IsClosedUnderIsomorphisms :=
  ⟨fun {_ _} e hX T _ hT hcl => T.prop_of_iso e (hX T hT hcl)⟩

private theorem isClosedUnderIso_of_stableUnderColimits_point {W : SSet.{u + 1}} [W.Quasicategory]
    {T : ObjectProperty W.HomotopyCategory}
    (hT : StableUnderColimitsOfShape T (Δ[0] : SSet.{u + 1})) :
    T.IsClosedUnderIsomorphisms := by
  refine ⟨fun {X Y} e hX => ?_⟩
  induction X using HomotopyCategory.rec with | mk x =>
  induction Y using HomotopyCategory.rec with | mk y =>
  let pt : SSet.{u + 1} := (Δ[0] : SSet.{u + 1})
  let i : pt ⟶ simplicialJoin pt pt := simplicialJoinInl pt pt
  have : ∀ n, Mono (i.app n) := fun n => (mono_iff_injective _).mpr fun a b _ =>
    stdSimplex.ext _ _ fun _ => Fin.ext (by omega)
  have : Mono i := NatTrans.mono_of_mono_app i
  let v : (simplicialJoin pt pt) _⦋0⦌ :=
    (simplicialJoinInr pt pt).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hv : ∀ a : pt _⦋0⦌, i.app (op ⦋0⦌) a ≠ v := by
    let p0 : Discrete PUnit.{u + 2} ⥤ ULift.{u + 1} (Fin 2) :=
      { obj _ := ULift.up 0
        map _ := 𝟙 _
        map_id _ := rfl
        map_comp _ _ := Subsingleton.elim _ _ }
    have : p0.Full := ⟨fun {X Y} _ => ⟨eqToHom (Subsingleton.elim X Y), Subsingleton.elim _ _⟩⟩
    have : p0.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    obtain ⟨ec, hec₁, hec₂⟩ := HigherAlgebra.Nerve.exists_rightConeIso_nerve p0
      (fun _ _ _ => Subsingleton.elim _ _) (ULift.up (1 : Fin 2))
      (fun d => by
        rcases d with ⟨d⟩
        fin_cases d
        · exact ⟨fun _ => ⟨⟨PUnit.unit⟩, rfl⟩, fun _ h => by cases h⟩
        · exact ⟨fun h => (h rfl).elim, fun ⟨_, h⟩ =>
            absurd (congrArg ULift.down h) (show (0 : Fin 2) ≠ 1 by decide)⟩)
      (fun d => ⟨{ default := homOfLE (ULift.up_le.mpr (Fin.le_last _))
                   uniq _ := Subsingleton.elim _ _ }⟩)
      (fun d f => by
        rcases d with ⟨d⟩
        have hf : (1 : Fin 2) ≤ d := ULift.up_le.mp (leOfHom f)
        fin_cases d
        · exact absurd hf (by decide)
        · rfl)
    let ept : pt ≅ nerve (Discrete PUnit.{u + 2}) :=
      { hom := SSet.const (nerveVertex ⟨PUnit.unit⟩)
        inv := stdSimplex.isTerminalObj₀.from _
        hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by ext n s }
    let φ : simplicialJoin pt pt ⟶ nerve (ULift.{u + 1} (Fin 2)) :=
      simplicialJoinBifunctor.map (ept.hom ×ₘ 𝟙 pt) ≫ ec.hom
    intro a h
    have hφ := congrArg (φ.app (op ⦋0⦌)) h
    have hl : φ.app (op ⦋0⦌) (i.app (op ⦋0⦌) a) = nerveVertex (ULift.up (0 : Fin 2)) := by
      change (simplicialJoinInl pt pt ≫ simplicialJoinBifunctor.map (ept.hom ×ₘ 𝟙 pt) ≫ ec.hom).app
        (op ⦋0⦌) a = _
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hec₁]
      exact ComposableArrows.ext₀ rfl
    have hr : φ.app (op ⦋0⦌) v = nerveVertex (ULift.up (1 : Fin 2)) := by
      change (simplicialJoinInr pt pt ≫ simplicialJoinBifunctor.map (ept.hom ×ₘ 𝟙 pt) ≫ ec.hom).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hec₂, Category.id_comp]
      rfl
    rw [hl, hr] at hφ
    have h01 := congrArg (fun F : (nerve (ULift.{u + 1} (Fin 2))) _⦋0⦌ => (F.obj 0).down) hφ
    exact absurd h01 (by decide)
  have hc : IsColimitDiagram (SSet.const x : simplicialJoin pt pt ⟶ W) :=
    isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) x
  have hx' : (SSet.const x : simplicialJoin pt pt ⟶ W).app (op ⦋0⦌) v = x := by
    have := congrArg SSet.yonedaEquiv
      (SSet.const_comp (X := pt) v (SSet.const x : simplicialJoin pt pt ⟶ W))
    rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
    exact this.symm
  have hiso : Nonempty (HomotopyCategory.mk ((SSet.const x : simplicialJoin pt pt ⟶ W).app (op ⦋0⦌) v) ≅
      HomotopyCategory.mk y) := ⟨eqToIso (congrArg HomotopyCategory.mk hx') ≪≫ e⟩
  obtain ⟨q, hqv, hqi, hhom⟩ := exists_areHomotopic_replace_vertex i hv (SSet.const x) hiso
  have hq : IsColimitDiagram q := (isColimitDiagram_iff_of_areHomotopic hhom).mp hc
  have hbase : ∀ a : pt _⦋0⦌, T (HomotopyCategory.mk ((simplicialJoinInl pt pt ≫ q).app (op ⦋0⦌) a)) := by
    intro a
    change T (HomotopyCategory.mk ((i ≫ q).app (op ⦋0⦌) a))
    rw [hqi]
    have ha : (i ≫ SSet.const x : pt ⟶ W).app (op ⦋0⦌) a = x := by
      have := congrArg SSet.yonedaEquiv (SSet.const_comp (X := pt) a (i ≫ SSet.const x))
      rw [SSet.comp_const, SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
      exact this.symm
    rwa [ha]
  have hapex := stableUnderColimitsOfShape_iff.mp hT q hq hbase
  have heq : colimitConeApex q = y := by
    unfold colimitConeApex
    have h1 := SSet.yonedaEquiv_comp (simplicialJoinInr pt (Δ[0] : SSet.{u + 1})) q
    have h2 : SSet.yonedaEquiv (simplicialJoinInr pt (Δ[0] : SSet.{u + 1})) = v := by
      have hc := congrArg SSet.yonedaEquiv
        (SSet.const_comp (X := pt) (stdSimplex.obj₀Equiv.symm 0 : pt _⦋0⦌) (simplicialJoinInr pt pt))
      rw [SSet.yonedaEquiv_const] at hc
      have hid : SSet.const (stdSimplex.obj₀Equiv.symm 0 : pt _⦋0⦌) = 𝟙 pt :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hid, Category.id_comp] at hc
      exact hc
    exact h1.trans ((congrArg (q.app (op ⦋0⦌)) h2).trans hqv)
  exact heq ▸ hapex

private theorem exists_iso_generatedPresheaves_finiteSpaces :
    let 𝒦 : ObjectProperty SSet.{u + 1} := fun K => K.Finite
    let A : SSet.{u} := (Δ[0] : SSet.{u})
    let a₀ : A _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let G := fullSubcategory (printedPresheaves A) (generatedPresheafObjects 𝒦 A)
    ∃ isoG : (G : SSet.{u + 1}) ≅ (finiteSpaces.{u} : SSet.{u + 1}),
      Nonempty (HomotopyCategory.mk
        ((generatedYoneda 𝒦 A ≫ isoG.hom).app (op ⦋0⦌) (ULift.up a₀)) ≅
        HomotopyCategory.mk
          ((toColimitClosure 𝒦 onePointSpaceVertex : (Δ[0] : SSet.{u + 1}) ⟶
            (finiteSpaces.{u} : SSet.{u + 1})).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))) := by
  intro 𝒦 A a₀ G
  let ev : printedPresheaves A ⟶ spaces.{u} :=
    evalAtVertex (printedYonedaEvaluationVertex a₀) spaces.{u}
  have : IsIso ev :=
    PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext _ fun f g => hom_ext_ulift_point_op f g
  let e : printedPresheaves A ≅ spaces.{u} := asIso ev
  have : IsIso e.hom := e.isIso_hom
  have : IsIso e.inv := e.isIso_inv
  have : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (G : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  have : IsFiniteSpace.{u}.IsClosedUnderIsomorphisms :=
    isClosedUnderIso_colimitClosure 𝒦 onePointSpaceVertex
  have : (generatedPresheafObjects 𝒦 A).IsClosedUnderIsomorphisms :=
    isClosedUnderIso_of_stableUnderColimits_point
      (stableUnderColimitsOfShape_generatedPresheafObjects (𝒦 := 𝒦) (A := A)
        (inferInstance : (Δ[0] : SSet.{u + 1}).Finite))
  -- The unique representable presheaf maps to a final space, isomorphic to `onePointSpace`.
  have hfin_rep : IsFinal spaces.{u}
      (e.hom.app (op ⦋0⦌) ((printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up a₀))) :=
    (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.hom) _).mp
      (isFinal_printedYonedaVertex isFinal_stdSimplex_zero)
  have hiso_pt : Nonempty (HomotopyCategory.mk
      (e.hom.app (op ⦋0⦌) ((printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up a₀))) ≅
      HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})) := by
    obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr hfin_rep).isTerminal_homotopyCategory
    obtain ⟨t₂⟩ :=
      ((SimplicialMap.isHFinal_iff_isFinal _).mpr isFinal_onePointSpace).isTerminal_homotopyCategory
    exact ⟨t₁.uniqueUpToIso t₂⟩
  -- `e.hom` identifies `generatedPresheafObjects 𝒦 A` with `IsFiniteSpace`.
  have hmem_fwd : ∀ x : (printedPresheaves A) _⦋0⦌,
      generatedPresheafObjects 𝒦 A (HomotopyCategory.mk x) →
        IsFiniteSpace (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) x)) := by
    intro x hx
    let T : ObjectProperty (printedPresheaves A).HomotopyCategory :=
      fun z => IsFiniteSpace ((mapHomotopyCategory e.hom).obj z)
    refine hx T ?_ ?_
    · intro a
      have ha : a = ULift.up a₀ := ULift.ext (stdSimplex.ext _ _ fun _ => Fin.ext (by omega))
      subst ha
      have h0 : IsFiniteSpace (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})) :=
        colimitClosure_app onePointSpaceVertex (stdSimplex.obj₀Equiv.symm 0)
      obtain ⟨iso⟩ := hiso_pt
      exact (IsFiniteSpace.prop_iff_of_iso iso).mpr h0
    · intro K hK
      refine stableUnderColimitsOfShape_iff.mpr fun q hq hk => ?_
      have hst := stableUnderColimitsOfShape_colimitClosure (𝒦 := 𝒦) onePointSpaceVertex hK
      have hqe : IsColimitDiagram (q ≫ e.hom) :=
        (isColimitDiagram_comp_iff_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso e.hom) q).mpr hq
      have ha := stableUnderColimitsOfShape_iff.mp hst (q ≫ e.hom) hqe hk
      have ha' : colimitConeApex (q ≫ e.hom) = e.hom.app (op ⦋0⦌) (colimitConeApex q) := by
        unfold colimitConeApex
        have hcomp : (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ q) ≫ e.hom =
            simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ q ≫ e.hom := Category.assoc _ _ _
        exact (congrArg SSet.yonedaEquiv hcomp.symm).trans (SSet.yonedaEquiv_comp _ _)
      change IsFiniteSpace (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) (colimitConeApex q)))
      exact ha' ▸ ha
  have hmem_bwd : ∀ y : spaces.{u} _⦋0⦌,
      IsFiniteSpace (HomotopyCategory.mk y) →
        generatedPresheafObjects 𝒦 A (HomotopyCategory.mk (e.inv.app (op ⦋0⦌) y)) := by
    intro y hy
    let T : ObjectProperty spaces.{u}.HomotopyCategory :=
      fun z => generatedPresheafObjects 𝒦 A ((mapHomotopyCategory e.inv).obj z)
    let : T.IsClosedUnderIsomorphisms :=
      ⟨fun iso hz => (generatedPresheafObjects 𝒦 A).prop_of_iso
        ((mapHomotopyCategory e.inv).mapIso iso) hz⟩
    refine hy T ?_ ?_
    · intro a
      have ha : a = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
      subst ha
      obtain ⟨iso⟩ := hiso_pt
      have hrep : generatedPresheafObjects 𝒦 A
          (HomotopyCategory.mk ((printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up a₀))) :=
        fun _ hT _ => hT (ULift.up a₀)
      have heq : (mapHomotopyCategory e.inv).obj
          (HomotopyCategory.mk (e.hom.app (op ⦋0⦌)
            ((printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up a₀)))) =
          HomotopyCategory.mk ((printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up a₀)) := by
        show HomotopyCategory.mk (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) _)) = _
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, e.hom_inv_id]
        rfl
      have hiso' : HomotopyCategory.mk ((printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up a₀)) ≅
          (mapHomotopyCategory e.inv).obj (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})) :=
        eqToIso heq.symm ≪≫ (mapHomotopyCategory e.inv).mapIso iso
      exact (generatedPresheafObjects 𝒦 A).prop_of_iso hiso' hrep
    · intro K hK
      refine stableUnderColimitsOfShape_iff.mpr fun q hq hk => ?_
      have hst := stableUnderColimitsOfShape_generatedPresheafObjects (𝒦 := 𝒦) (A := A) hK
      have hqe : IsColimitDiagram (q ≫ e.inv) :=
        (isColimitDiagram_comp_iff_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso e.inv) q).mpr hq
      have ha := stableUnderColimitsOfShape_iff.mp hst (q ≫ e.inv) hqe hk
      have ha' : colimitConeApex (q ≫ e.inv) = e.inv.app (op ⦋0⦌) (colimitConeApex q) := by
        unfold colimitConeApex
        have hcomp : (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ q) ≫ e.inv =
            simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ q ≫ e.inv := Category.assoc _ _ _
        exact (congrArg SSet.yonedaEquiv hcomp.symm).trans (SSet.yonedaEquiv_comp _ _)
      change generatedPresheafObjects 𝒦 A (HomotopyCategory.mk (e.inv.app (op ⦋0⦌) (colimitConeApex q)))
      exact ha' ▸ ha
  let φ : (G : SSet.{u + 1}) ⟶ (finiteSpaces.{u} : SSet.{u + 1}) :=
    Subcomplex.lift (G.ι ≫ e.hom) (range_le_fullSubcategory_of_vertices _ _ fun x =>
      hmem_fwd x.val ((mem_fullSubcategory_obj_zero _ _).mp x.property))
  let ψ : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ (G : SSet.{u + 1}) :=
    Subcomplex.lift (finiteSpaces.{u}.ι ≫ e.inv) (range_le_fullSubcategory_of_vertices _ _ fun y =>
      hmem_bwd y.val ((mem_fullSubcategory_obj_zero _ _).mp y.property))
  have hφ : φ ≫ finiteSpaces.{u}.ι = G.ι ≫ e.hom := Subcomplex.lift_ι _ _
  have hψ : ψ ≫ G.ι = finiteSpaces.{u}.ι ≫ e.inv := Subcomplex.lift_ι _ _
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply (cancel_mono G.ι).mp
    rw [Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc, e.hom_inv_id,
      Category.comp_id, Category.id_comp]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply (cancel_mono finiteSpaces.{u}.ι).mp
    rw [Category.assoc, hφ, ← Category.assoc, hψ, Category.assoc, e.inv_hom_id,
      Category.comp_id, Category.id_comp]
  let isoG : (G : SSet.{u + 1}) ≅ (finiteSpaces.{u} : SSet.{u + 1}) := ⟨φ, ψ, hφψ, hψφ⟩
  refine ⟨isoG, ?_⟩
  obtain ⟨iso⟩ := hiso_pt
  have hff := (isFullyFaithful_fullSubcategory_ι IsFiniteSpace).ordinary.some
  have hv₁ : (generatedYoneda 𝒦 A ≫ isoG.hom ≫ finiteSpaces.{u}.ι).app (op ⦋0⦌) (ULift.up a₀) =
      e.hom.app (op ⦋0⦌) ((printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up a₀)) := by
    have h1 : isoG.hom ≫ finiteSpaces.{u}.ι = G.ι ≫ e.hom := hφ
    have h2 : generatedYoneda 𝒦 A ≫ G.ι = printedYonedaEmbedding A := generatedYoneda_ι 𝒦 A
    rw [h1, ← Category.assoc (generatedYoneda 𝒦 A), h2]
    rfl
  have hv₂ : ((toColimitClosure 𝒦 onePointSpaceVertex : (Δ[0] : SSet.{u + 1}) ⟶
        (finiteSpaces.{u} : SSet.{u + 1})) ≫ finiteSpaces.{u}.ι).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = spaces.ofKan onePointSpace.{u} := by
    change (toColimitClosure 𝒦 onePointSpaceVertex ≫ (fullSubcategory _ _).ι).app (op ⦋0⦌) _ = _
    rw [toColimitClosure_ι]
    rfl
  exact ⟨hff.preimageIso (eqToIso (congrArg HomotopyCategory.mk hv₁) ≪≫ iso ≪≫
    eqToIso (congrArg HomotopyCategory.mk hv₂.symm))⟩

private theorem areHomotopic_from_point {X : SSet.{u + 1}} [X.Quasicategory]
    {f g : (Δ[0] : SSet.{u + 1}) ⟶ X}
    (iso : HomotopyCategory.mk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :
    AreHomotopic f g := by
  have : ((ihom (Δ[0] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let e_ev := evalAtVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u + 1}) _⦋0⦌) X
  have : IsIso e_ev :=
    PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext _
      (fun a b => stdSimplex.isTerminalObj₀.hom_ext a b)
  rw [areHomotopic_iff_nonempty_iso]
  have : (mapHomotopyCategory e_ev).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences.of_isIso e_ev)).isEquivalence_mapHomotopyCategory
  have hvL : e_ev.app (op ⦋0⦌) (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 1}) X f) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
    evalAtVertex_app_functionSpaceVertexEquiv f (stdSimplex.obj₀Equiv.symm 0)
  have hvR : e_ev.app (op ⦋0⦌) (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 1}) X g) =
      g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
    evalAtVertex_app_functionSpaceVertexEquiv g (stdSimplex.obj₀Equiv.symm 0)
  exact ⟨(mapHomotopyCategory e_ev).preimageIso
    (eqToIso (congrArg HomotopyCategory.mk hvL) ≪≫ iso ≪≫
      eqToIso (congrArg HomotopyCategory.mk hvR.symm))⟩

private theorem isFreeCocompletion_finiteSpaces :
    IsFreeCocompletion (fun K : SSet.{u + 1} => K.Finite) ∅
      (toColimitClosure (fun K : SSet.{u + 1} => K.Finite) onePointSpaceVertex) := by
  let 𝒦 : ObjectProperty SSet.{u + 1} := fun K => K.Finite
  let A : SSet.{u} := (Δ[0] : SSet.{u})
  let a₀ : A _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hgen := isFreeCocompletion_generatedYoneda (A := A) (𝒦 := 𝒦)
    (fun K hK => @LocalMorphismClasses.small_of_finite _ hK)
  obtain ⟨isoG, ⟨iso_fin⟩⟩ := exists_iso_generatedPresheaves_finiteSpaces.{u}
  have : IsIso isoG.hom := isoG.isIso_hom
  have : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  have h1 := hgen.comp_categoricalEquivalences (categoricalEquivalences.of_isIso isoG.hom)
  let u : (Δ[0] : SSet.{u + 1}) ≅ (SSet.uliftFunctor.{u + 1, u}).obj A :=
    { hom := SSet.const (ULift.up a₀)
      inv := stdSimplex.isTerminalObj₀.from _
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := hom_ext_ulift_point _ _ }
  let toFin : (Δ[0] : SSet.{u + 1}) ⟶ (finiteSpaces.{u} : SSet.{u + 1}) :=
    toColimitClosure 𝒦 onePointSpaceVertex
  have hu0 : (u.hom ≫ generatedYoneda 𝒦 A ≫ isoG.hom).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) =
      (generatedYoneda 𝒦 A ≫ isoG.hom).app (op ⦋0⦌) (ULift.up a₀) := rfl
  have h2 : AreHomotopic (u.hom ≫ generatedYoneda 𝒦 A ≫ isoG.hom) toFin :=
    areHomotopic_from_point (eqToIso (congrArg HomotopyCategory.mk hu0) ≪≫ iso_fin)
  -- Use `empty_iff` directly to transfer along the isomorphism `u` on the source.
  change IsFreeCocompletion 𝒦 ∅ toFin
  rw [IsFreeCocompletion.empty_iff] at h1 ⊢
  refine ⟨finiteSpaces_quasicategory, h1.2.1, fun D _ hD => ?_⟩
  have heq := h1.2.2 D hD
  have hpre_iso : IsIso ((pre u.hom).app D) :=
    ⟨(pre u.inv).app D,
      by rw [← NatTrans.comp_app, ← pre_map, u.inv_hom_id, pre_id]; rfl,
      by rw [← NatTrans.comp_app, ← pre_map, u.hom_inv_id, pre_id]; rfl⟩
  have hpre : categoricalEquivalences ((pre u.hom).app D) :=
    categoricalEquivalences.of_isIso ((pre u.hom).app D)
  have hcomp : categoricalEquivalences ((functorsPreservingColimits 𝒦
      (finiteSpaces.{u} : SSet.{u + 1}) D).ι ≫
      (pre (u.hom ≫ generatedYoneda 𝒦 A ≫ isoG.hom)).app D) := by
    rw [pre_map, NatTrans.comp_app, ← Category.assoc]
    exact categoricalEquivalences.comp_mem _ _ heq hpre
  have hhom : AreHomotopic
      ((functorsPreservingColimits 𝒦 (finiteSpaces.{u} : SSet.{u + 1}) D).ι ≫
        (pre (u.hom ≫ generatedYoneda 𝒦 A ≫ isoG.hom)).app D)
      ((functorsPreservingColimits 𝒦 (finiteSpaces.{u} : SSet.{u + 1}) D).ι ≫
        (pre toFin).app D) := by
    have : ((ihom (Δ[0] : SSet.{u + 1})).obj D).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    exact (HigherToposTheory.LiteralColimitPreservingPresentability.areHomotopic_pre
      (D := D) h2).comp_left _
  exact (categoricalEquivalences_iff_of_areHomotopic hhom).mp hcomp

/-- Higher Algebra, Remark 1.4.2.6 (p. 141). For every quasicategory `D` admitting finite
colimits, evaluation at the generating one-point space restricts to a categorical equivalence
from right exact functors on `finiteSpaces.{u}` to `D`. -/
theorem isCategoricalEquivalence_evalAtVertex_rightExact_finiteSpaces
    (D : SSet.{u + 1}) [D.Quasicategory] (hD : AdmitsFiniteColimits D) :
    let S : SSet.{u + 1} := finiteSpaces.{u}
    let pt : S _⦋0⦌ :=
      (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)
    let R := fullSubcategory ((ihom S).obj D) fun x =>
      IsRightExact ((functionSpaceVertexEquiv S D).symm (HomotopyCategory.objEquiv x))
    SimplicialMap.IsCategoricalEquivalence (R.ι ≫ evalAtVertex pt D) := by
  intro S pt R
  let 𝒦 : ObjectProperty SSet.{u + 1} := fun K => K.Finite
  let : S.Quasicategory := finiteSpaces_quasicategory
  let toFin : (Δ[0] : SSet.{u + 1}) ⟶ S := toColimitClosure 𝒦 onePointSpaceVertex
  have hR_eq : R = functorsPreservingColimits 𝒦 S D := by
    ext n σ
    change σ ∈ (fullSubcategory _ _).obj n ↔ σ ∈ (fullSubcategory _ _).obj n
    rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
    apply forall_congr'
    intro v
    rw [isRightExact_iff_preservesFiniteColimits
      ((FiniteLimitColimit.isKappaClosed_aleph0_iff_admitsFiniteColimits S).mpr
        admitsFiniteColimits_finiteSpaces)]
    exact ⟨fun hf K hK q hq => @hf K hK q hq, fun hf K hK q hq => hf (K := K) hK q hq⟩
  have hfree : categoricalEquivalences ((functorsPreservingColimits 𝒦 S D).ι ≫ (pre toFin).app D) :=
    (IsFreeCocompletion.empty_iff.mp isFreeCocompletion_finiteSpaces.{u}).2.2 D
      (fun K hK => @hD K hK)
  have : IsIso (evalAtVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u + 1}) _⦋0⦌) D) :=
    PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext _
      (fun f g => stdSimplex.isTerminalObj₀.hom_ext f g)
  have hev : (functorsPreservingColimits 𝒦 S D).ι ≫ (pre toFin).app D ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D =
      (functorsPreservingColimits 𝒦 S D).ι ≫ evalAtVertex pt D := by
    rw [pre_app_comp_evalAtVertex]
    rfl
  have hcat : categoricalEquivalences ((functorsPreservingColimits 𝒦 S D).ι ≫ evalAtVertex pt D) := by
    rw [← hev, ← Category.assoc]
    exact categoricalEquivalences.comp_mem _ _ hfree (categoricalEquivalences.of_isIso _)
  rw [hR_eq]
  exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hcat

/-- A representative of the pointed zero-sphere exists in `pointedFiniteSpaces.{u}`. -/
theorem nonempty_zeroSphere :
    Nonempty {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x} := by
  let S : SSet.{u + 1} := finiteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let pt : S _⦋0⦌ :=
    (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  have hpt : IsFinal S pt := by
    have hval : finiteSpaces.{u}.ι.app (op ⦋0⦌) pt = spaces.ofKan onePointSpace.{u} :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (toColimitClosure_ι (fun K => K.Finite) onePointSpaceVertex) (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)
    exact isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι IsFiniteSpace)
      (hval.symm ▸ isFinal_onePointSpace)
  let q : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ S) := fun _ => SSet.const pt
  let leg := simplicialUndercategoryChange (r := q ⟨true⟩) (Sigma.desc q)
    (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) ⟨true⟩)
    (𝟙 S) (by rw [Category.comp_id, Sigma.ι_comp_desc])
  let mark := leg ≫ finalUndercategoryToPointed hpt
  obtain ⟨c, hc⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit S).mp
    admitsFiniteColimits_finiteSpaces (∐ fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1}))
    (Sigma.desc q)
  exact ⟨⟨mark.app (op ⦋0⦌) c, hpt, c, hc, ⟨Iso.refl _⟩⟩⟩

end HigherAlgebra.Spectra
