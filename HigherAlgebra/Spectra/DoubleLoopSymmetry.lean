module

public import HigherAlgebra.Pointed.LoopFunctor
public import HigherAlgebra.Pointed.SuspensionGroup
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Limits.KanExtensionHomotopies
import HigherAlgebra.Limits.OppositeSquares
import HigherAlgebra.Limits.PosetKanExtensions
import HigherAlgebra.Limits.Rectangles
import HigherAlgebra.Limits.SquareMaps
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Nerve.CostructuredArrowCones
import HigherAlgebra.Nerve.SmallKanExtensions
import HigherAlgebra.Pointed.LoopTower
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.RepresentedMorphisms
import HigherAlgebra.Quasicategories.TransformationComponents
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FunctorCategory
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PosetColimitTransitivity
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison

/-!
# Symmetry of double loops in a pointed quasicategory

Let `D` be a pointed quasicategory admitting finite limits and let `t` be a loop section on `D`
with loop functor `Ω = loopFunctor t`. Comparing the two double loop squares `Ω ≫ t` and
`t ≫ (ihom Q).map Ω` over `Ω` yields a natural automorphism `swap : Ω ≫ Ω ⟶ Ω ≫ Ω` in
`h(Fun(D, D))`. Transposing the loop square `t` yields a natural involution `inv : Ω ⟶ Ω` in
`h(Fun(D, D))`.

We prove that `swap = Ω(inv)` and `inv(Ω) ≫ swap = 𝟙` in `h(Fun(D, D))`. The proof dualizes to a
double suspension cube `Q ⊗ Q ⟶ C` in `C = Fun(D, D)ᵒᵖ` and constructs a 12-element finite poset
`RotPoset0` containing the 8-element punctured boundary `SubPoset0` of `Λ[2, 0] ⊗ Λ[2, 0]`,
together with a two-step monotone homotopy between the inclusion and the 90-degree rotation.
By Quillen's Theorem A (`isCofinal_nerveMap_iff`), the inclusion is cofinal on the cones, so the
90-degree rotation induces the identity on the double suspension `Σ(Σ X)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open HigherToposTheory.CoefficientSheafIntersection
  (functorSwapIso functorSwapIso_hom_evalAtVertex functorSwapIso_inv_evalAtVertex)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.SliceClassification (homEdge homotopyPostcomp homotopyPrecomp)
open LeanFormalizations.Quasicategories (IsPointed IsZero IsInitial IsFinal)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Spectra

private theorem natTransComponent_whiskerLeft_eq {L K Y : SSet.{u}} [Y.Quasicategory]
    (k : L ⟶ K) {f g : K ⟶ Y} {f' g' : L ⟶ Y} (hf : k ≫ f = f') (hg : k ≫ g = g')
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) (x : L _⦋0⦌) :
    natTransComponent (natTransWhiskerLeft k hf hg φ) x =
      eqToHom (congrArg (fun t : L ⟶ Y => HomotopyCategory.mk (t.app (op ⦋0⦌) x)) hf.symm) ≫
        natTransComponent φ (k.app (op ⦋0⦌) x) ≫
        eqToHom (congrArg (fun t : L ⟶ Y => HomotopyCategory.mk (t.app (op ⦋0⦌) x)) hg) := by
  subst hf hg
  exact (natTransComponent_whiskerLeft k φ x).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem natTransWhiskerLeft_eq {L K Y : SSet.{u}} (k : L ⟶ K) {f g : K ⟶ Y}
    {f' g' : L ⟶ Y} (hf : k ≫ f = f') (hg : k ≫ g = g') :
    ∃ p q, natTransWhiskerLeft k hf hg =
      fun φ ↦ eqToHom p ≫ (mapHomotopyCategory ((pre k).app Y)).map φ ≫ eqToHom q :=
  ⟨_, _, rfl⟩

private theorem natTransComponent_eq_of_vertex_eq {K C : SSet.{u}} [C.Quasicategory]
    {f g : K ⟶ C} (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) {v w : K _⦋0⦌} (h : v = w) :
    natTransComponent φ v =
      eqToHom (congrArg (fun u => mk (f.app (op ⦋0⦌) u)) h) ≫
      natTransComponent φ w ≫
      eqToHom (congrArg (fun u => mk (g.app (op ⦋0⦌) u)) h.symm) := by
  subst h; simp

private def homotopyCast {K C : SSet.{u}} {f f' g g' : K ⟶ C}
    (hf : f = f') (hg : g = g') (H : SSet.Homotopy f g) : SSet.Homotopy f' g' :=
  hf ▸ hg ▸ H

private theorem homotopyCast_h {K C : SSet.{u}} {f g f' g' : K ⟶ C}
    (hf : f = f') (hg : g = g') (H : SSet.Homotopy f g) :
    (homotopyCast hf hg H).h = H.h := by
  subst hf hg; rfl

private theorem isPointwiseLeftKan_iso_comp_iff {A B C : SSet.{u}} [C.Quasicategory] (e : A ≅ B)
    (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ C) :
    IsPointwiseLeftKan (P.inverseImage (mapHomotopyCategory e.hom)) (e.hom ≫ F) ↔
      IsPointwiseLeftKan P F := by
  have he : IsRightFibration e.hom :=
    (isRightFibration_iff_rightFibrations _).2 (MorphismProperty.of_isIso _ _)
  have h (x : A _⦋0⦌) : IsColimitDiagram (inducedCommaCone P F (e.hom.app (op ⦋0⦌) x)) ↔
      IsColimitDiagram (inducedCommaCone (P.inverseImage (mapHomotopyCategory e.hom))
        (e.hom ≫ F) x) := by
    rw [← commaProjection_inducedCone e.hom P F x]
    exact isColimitDiagram_restrict_iff
      (isCofinal_of_trivialKanFibrations (trivialKanFibrations_commaProjection e.hom he P x)) _
  refine ⟨fun H y ↦ ?_, fun H x ↦ (h x).1 (H _)⟩
  have hy : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y) = y := Iso.inv_hom_id_app_apply _ _ _
  rw [← hy]
  exact (h _).2 (H _)

private theorem represents_const_eqToHom {C : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
    (hx : x = z) (hy : y = z) :
    Represents (SSet.const z : (Δ[1] : SSet.{u}) ⟶ C)
      (eqToHom (congrArg mk (hx.trans hy.symm))) := by
  subst hx hy
  exact represents_const _

/-! ### Part 1: The 12-element rotation poset and cofinality -/

private inductive SubPoset0 : Type where
  | mid (k : Fin 4)
  | top (k : Fin 4)
deriving DecidableEq

private inductive RotPoset0 : Type where
  | bot (k : Fin 4)
  | mid (k : Fin 4)
  | top (k : Fin 4)
deriving DecidableEq

private def subLe (a b : SubPoset0) : Bool := match a, b with
  | .mid i, .mid j => i == j
  | .mid i, .top j => i == j || i == j + 1
  | .top _, .mid _ => false
  | .top i, .top j => i == j

private def rotLe (a b : RotPoset0) : Bool := match a, b with
  | .bot i, .bot j => i == j
  | .bot i, .mid j => j == i || j == i + 1
  | .bot i, .top j => j == i - 1 || j == i || j == i + 1
  | .mid _, .bot _ => false
  | .mid i, .mid j => i == j
  | .mid i, .top j => i == j || i == j + 1
  | .top _, .bot _ => false
  | .top _, .mid _ => false
  | .top i, .top j => i == j

private instance : PartialOrder SubPoset0 where
  le a b := subLe a b = true
  le_refl a := by cases a <;> simp [subLe]
  le_trans a b c := by
    cases a with | mid i => _ | top i => _
    all_goals cases b with | mid j => _ | top j => _
    all_goals cases c with | mid k => _ | top k => _
    all_goals revert i j k; decide
  le_antisymm a b := by
    cases a with | mid i => _ | top i => _
    all_goals cases b with | mid j => _ | top j => _
    all_goals revert i j; decide

private instance : DecidableRel ((· ≤ ·) : SubPoset0 → SubPoset0 → Prop) :=
  fun a b => inferInstanceAs (Decidable (subLe a b = true))

private instance : PartialOrder RotPoset0 where
  le a b := rotLe a b = true
  le_refl a := by cases a <;> simp [rotLe]
  le_trans a b c := by
    cases a with | bot i => _ | mid i => _ | top i => _
    all_goals cases b with | bot j => _ | mid j => _ | top j => _
    all_goals cases c with | bot k => _ | mid k => _ | top k => _
    all_goals revert i j k; decide
  le_antisymm a b := by
    cases a with | bot i => _ | mid i => _ | top i => _
    all_goals cases b with | bot j => _ | mid j => _ | top j => _
    all_goals revert i j; decide

private instance : DecidableRel ((· ≤ ·) : RotPoset0 → RotPoset0 → Prop) :=
  fun a b => inferInstanceAs (Decidable (rotLe a b = true))

private instance {α : Type} [Preorder α] {x y : AsSmall.{u} α} : Subsingleton (x ⟶ y) :=
  ⟨fun f g => ULift.ext (Subsingleton.elim f.down g.down)⟩

private abbrev orderIsoToHom {α β : Type} [Preorder α] [Preorder β] (e : α ≃o β) : α →o β :=
  ⟨e, e.monotone⟩

private def withBotMap {α β : Type} [Preorder α] [Preorder β] (f : α →o β) :
    WithBot α →o WithBot β where
  toFun := WithBot.map f
  monotone' x y h := by
    induction x using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe a =>
      induction y using WithBot.recBotCoe with
      | bot => exact absurd h (not_le_of_gt (WithBot.bot_lt_coe _))
      | coe b => exact WithBot.coe_le_coe.mpr (f.monotone (WithBot.coe_le_coe.mp h))

private def withTopMap {α β : Type} [Preorder α] [Preorder β] (f : α →o β) :
    WithTop α →o WithTop β where
  toFun := WithTop.map f
  monotone' x y h := by
    induction x using WithTop.recTopCoe with
    | top =>
      induction y using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe b => exact absurd h (not_le_of_gt (WithTop.coe_lt_top _))
    | coe a =>
      induction y using WithTop.recTopCoe with
      | top => exact le_top
      | coe b => exact WithTop.coe_le_coe.mpr (f.monotone (WithTop.coe_le_coe.mp h))

private def incPoset0 : SubPoset0 →o RotPoset0 where
  toFun
    | .mid k => .mid k
    | .top k => .top k
  monotone' a b := by
    cases a with | mid i => _ | top i => _
    all_goals cases b with | mid j => _ | top j => _
    all_goals revert i j; decide

private def rotPoset0 : SubPoset0 ≃o SubPoset0 where
  toFun
    | .mid k => .mid (k + 1)
    | .top k => .top (k + 1)
  invFun
    | .mid k => .mid (k - 1)
    | .top k => .top (k - 1)
  left_inv a := by cases a with | mid i => revert i; decide | top i => revert i; decide
  right_inv a := by cases a with | mid i => revert i; decide | top i => revert i; decide
  map_rel_iff' {a b} := by
    cases a with | mid i => _ | top i => _
    all_goals cases b with | mid j => _ | top j => _
    all_goals revert i j; decide

private def midPoset0 : SubPoset0 →o RotPoset0 where
  toFun
    | .mid k => .bot k
    | .top k => .mid (k + 1)
  monotone' a b := by
    cases a with | mid i => _ | top i => _
    all_goals cases b with | mid j => _ | top j => _
    all_goals revert i j; decide

private theorem midPoset0_le_inc (a : SubPoset0) : midPoset0 a ≤ incPoset0 a := by
  cases a with | mid i => revert i; decide | top i => revert i; decide

private theorem midPoset0_le_inc_rot (a : SubPoset0) :
    midPoset0 a ≤ incPoset0 (rotPoset0 a) := by
  cases a with | mid i => revert i; decide | top i => revert i; decide

/-- The 9-element cone `WithBot SubPoset0`, isomorphic to `Λ[2, 0] ⊗ Λ[2, 0]`. -/
private abbrev SubP : Type := WithBot SubPoset0

/-- The 13-element cone `WithBot RotPoset0`. -/
private abbrev RotP : Type := WithBot RotPoset0

private def i₀Map : SubP →o RotP := withBotMap incPoset0

private def rotMap : SubP ≃o SubP where
  toFun := WithBot.map rotPoset0
  invFun := WithBot.map rotPoset0.symm
  left_inv x := by
    induction x using WithBot.recBotCoe with
    | bot => rfl
    | coe a => exact congrArg (↑· : SubPoset0 → SubP) (rotPoset0.left_inv a)
  right_inv x := by
    induction x using WithBot.recBotCoe with
    | bot => rfl
    | coe a => exact congrArg (↑· : SubPoset0 → SubP) (rotPoset0.right_inv a)
  map_rel_iff' {x y} := by
    induction x using WithBot.recBotCoe with
    | bot =>
      induction y using WithBot.recBotCoe with
      | bot => simp [WithBot.map]
      | coe b =>
        simp only [bot_le, iff_true]
        change (⊥ : SubP) ≤ (rotPoset0 b : SubP)
        exact bot_le
    | coe a =>
      induction y using WithBot.recBotCoe with
      | bot =>
        simp only [not_le_of_gt (WithBot.bot_lt_coe a), iff_false]
        change ¬ ((rotPoset0 a : SubP) ≤ (⊥ : SubP))
        exact not_le_of_gt (WithBot.bot_lt_coe _)
      | coe b => exact WithBot.coe_le_coe.trans (rotPoset0.map_rel_iff.trans WithBot.coe_le_coe.symm)

private def i₁Map : SubP →o RotP := i₀Map.comp (orderIsoToHom rotMap)

private def mMap : SubP →o RotP := withBotMap midPoset0

private theorem mMap_le_i₀ (x : SubP) : mMap x ≤ i₀Map x := by
  induction x using WithBot.recBotCoe with
  | bot => exact le_rfl
  | coe a => exact WithBot.coe_le_coe.mpr (midPoset0_le_inc a)

private theorem mMap_le_i₁ (x : SubP) : mMap x ≤ i₁Map x := by
  induction x using WithBot.recBotCoe with
  | bot => exact le_rfl
  | coe a => exact WithBot.coe_le_coe.mpr (midPoset0_le_inc_rot a)

private def piMap : RotP →o Fin 2 where
  toFun
    | ⊥ => 0
    | (x : RotPoset0) => 1
  monotone' x y h := by
    induction x using WithBot.recBotCoe with
    | bot => exact Fin.zero_le _
    | coe a =>
      induction y using WithBot.recBotCoe with
      | bot => exact absurd h (not_le_of_gt (WithBot.bot_lt_coe _))
      | coe b => exact le_rfl

private def piSubMap : SubP →o Fin 2 := piMap.comp i₀Map

private theorem piMap_comp_i₁ : piMap.comp i₁Map = piSubMap := by
  ext x
  induction x using WithBot.recBotCoe with
  | bot => rfl
  | coe a => rfl

private theorem piMap_comp_m : piMap.comp mMap = piSubMap := by
  ext x
  induction x using WithBot.recBotCoe with
  | bot => rfl
  | coe a => rfl

/-- The contraction on the 5-element fiber `bot k / SubP`:
`top (k-1) ← mid k → top k ← mid (k+1) → top (k+1)` contracts to `top k`. -/
private def fiberRetract (k : Fin 4) (a : SubPoset0) : SubPoset0 := match a with
  | .mid i => if i == k then .mid k else .mid (k + 1)
  | .top i =>
      if i == k - 1 then .mid k
      else if i == k then .top k
      else .mid (k + 1)

private theorem fiberRetract_mem (k : Fin 4) (a : SubPoset0) (ha : RotPoset0.bot k ≤ incPoset0 a) :
    RotPoset0.bot k ≤ incPoset0 (fiberRetract k a) := by
  cases a with
  | mid i => revert k i ha; decide
  | top i => revert k i ha; decide

private theorem fiberRetract_le (k : Fin 4) (a : SubPoset0) (ha : RotPoset0.bot k ≤ incPoset0 a) :
    fiberRetract k a ≤ a := by
  cases a with
  | mid i => revert k i ha; decide
  | top i => revert k i ha; decide

private theorem fiberRetract_le_top (k : Fin 4) (a : SubPoset0) (ha : RotPoset0.bot k ≤ incPoset0 a) :
    fiberRetract k a ≤ SubPoset0.top k := by
  cases a with
  | mid i => revert k i ha; decide
  | top i => revert k i ha; decide

private theorem fiberRetract_mono (k : Fin 4) (a b : SubPoset0)
    (ha : RotPoset0.bot k ≤ incPoset0 a) (hb : RotPoset0.bot k ≤ incPoset0 b) (hab : a ≤ b) :
    fiberRetract k a ≤ fiberRetract k b := by
  cases a with | mid i => _ | top i => _
  all_goals cases b with | mid j => _ | top j => _
  all_goals revert k i j ha hb hab; decide

private theorem bot_le_inc_top (k : Fin 4) : RotPoset0.bot k ≤ incPoset0 (SubPoset0.top k) := by
  revert k; decide

private theorem isCofinal_i₀ : IsCofinal (smallNerveMap.{u} i₀Map.monotone.functor) := by
  refine (isCofinal_nerveMap_iff _).mpr fun d => ?_
  rcases d with ⟨d⟩
  induction d using WithBot.recBotCoe with
  | bot =>
    change IsWeaklyContractible (nerve (StructuredArrow (AsSmall.up.obj (⊥ : RotP))
      (smallFunctor.{u} i₀Map.monotone.functor)))
    refine isWeaklyContractible_nerve_of_isInitial
      (c := StructuredArrow.mk (Y := AsSmall.up.obj (⊥ : SubP)) (AsSmall.up.map (homOfLE le_rfl)))
      (IsInitial.ofUniqueHom (fun s => StructuredArrow.homMk
        (AsSmall.up.map (homOfLE bot_le)) (Subsingleton.elim _ _))
        fun _ _ => by apply StructuredArrow.hom_ext; exact Subsingleton.elim _ _)
  | coe r =>
    cases r with
    | mid k =>
      change IsWeaklyContractible (nerve (StructuredArrow (AsSmall.up.obj ((RotPoset0.mid k : RotPoset0) : RotP))
        (smallFunctor.{u} i₀Map.monotone.functor)))
      refine isWeaklyContractible_nerve_of_isInitial
        (c := StructuredArrow.mk (Y := AsSmall.up.obj ((SubPoset0.mid k : SubPoset0) : SubP))
          (AsSmall.up.map (homOfLE le_rfl)))
        (IsInitial.ofUniqueHom (fun s => StructuredArrow.homMk (AsSmall.up.map (homOfLE (by
          have hs : (RotPoset0.mid k : RotP) ≤ i₀Map (AsSmall.down.obj s.right) :=
            leOfHom s.hom.down
          cases hx : AsSmall.down.obj s.right with
          | none =>
            rw [hx] at hs
            exact absurd hs (not_le_of_gt (WithBot.bot_lt_coe _))
          | some a =>
            rw [hx] at hs
            have hs' : RotPoset0.mid k ≤ incPoset0 a := WithBot.coe_le_coe.mp hs
            change ((SubPoset0.mid k : SubPoset0) : SubP) ≤ AsSmall.down.obj s.right
            rw [hx]
            refine WithBot.coe_le_coe.mpr ?_
            cases a with
            | mid j => exact (show ∀ k j : Fin 4, RotPoset0.mid k ≤ incPoset0 (.mid j) →
                SubPoset0.mid k ≤ .mid j by decide) k j hs'
            | top j => exact (show ∀ k j : Fin 4, RotPoset0.mid k ≤ incPoset0 (.top j) →
                SubPoset0.mid k ≤ .top j by decide) k j hs')))
          (Subsingleton.elim _ _))
          fun _ _ => by apply StructuredArrow.hom_ext; exact Subsingleton.elim _ _)
    | top k =>
      change IsWeaklyContractible (nerve (StructuredArrow (AsSmall.up.obj ((RotPoset0.top k : RotPoset0) : RotP))
        (smallFunctor.{u} i₀Map.monotone.functor)))
      refine isWeaklyContractible_nerve_of_isInitial
        (c := StructuredArrow.mk (Y := AsSmall.up.obj ((SubPoset0.top k : SubPoset0) : SubP))
          (AsSmall.up.map (homOfLE le_rfl)))
        (IsInitial.ofUniqueHom (fun s => StructuredArrow.homMk (AsSmall.up.map (homOfLE (by
          have hs : (RotPoset0.top k : RotP) ≤ i₀Map (AsSmall.down.obj s.right) :=
            leOfHom s.hom.down
          cases hx : AsSmall.down.obj s.right with
          | none =>
            rw [hx] at hs
            exact absurd hs (not_le_of_gt (WithBot.bot_lt_coe _))
          | some a =>
            rw [hx] at hs
            have hs' : RotPoset0.top k ≤ incPoset0 a := WithBot.coe_le_coe.mp hs
            change ((SubPoset0.top k : SubPoset0) : SubP) ≤ AsSmall.down.obj s.right
            rw [hx]
            refine WithBot.coe_le_coe.mpr ?_
            cases a with
            | mid j => exact (show ∀ k j : Fin 4, RotPoset0.top k ≤ incPoset0 (.mid j) →
                SubPoset0.top k ≤ .mid j by decide) k j hs'
            | top j => exact (show ∀ k j : Fin 4, RotPoset0.top k ≤ incPoset0 (.top j) →
                SubPoset0.top k ≤ .top j by decide) k j hs')))
          (Subsingleton.elim _ _))
          fun _ _ => by apply StructuredArrow.hom_ext; exact Subsingleton.elim _ _)
    | bot k =>
      -- Two-step contraction `id ← F → const (top k)` on the 5-element fiber.
      change IsWeaklyContractible (nerve (StructuredArrow (AsSmall.up.obj ((RotPoset0.bot k : RotPoset0) : RotP))
        (smallFunctor.{u} i₀Map.monotone.functor)))
      let SA := StructuredArrow (AsSmall.up.obj ((RotPoset0.bot k : RotPoset0) : RotP))
        (smallFunctor.{u} i₀Map.monotone.functor)
      have thin {X Y : SA} (p q : X ⟶ Y) : p = q := by
        apply StructuredArrow.hom_ext
        exact Subsingleton.elim _ _
      have val_ne_bot (X : SA) : ∃ a : SubPoset0, AsSmall.down.obj X.right = (a : SubP) := by
        have hs : (RotPoset0.bot k : RotP) ≤ i₀Map (AsSmall.down.obj X.right) :=
          leOfHom X.hom.down
        cases hx : AsSmall.down.obj X.right with
        | none =>
          rw [hx] at hs
          exact absurd hs (not_le_of_gt (WithBot.bot_lt_coe _))
        | some a => exact ⟨a, rfl⟩
      let objOf (a : SubPoset0) (ha : RotPoset0.bot k ≤ incPoset0 a) : SA :=
        StructuredArrow.mk (Y := AsSmall.up.obj (a : SubP))
          (AsSmall.up.map (homOfLE (WithBot.coe_le_coe.mpr ha)))
      let topObj : SA := objOf (.top k) (bot_le_inc_top k)
      let F : SA ⥤ SA :=
        { obj X :=
            let a := (val_ne_bot X).choose
            have ha : RotPoset0.bot k ≤ incPoset0 a := by
              have hs : (RotPoset0.bot k : RotP) ≤ i₀Map (AsSmall.down.obj X.right) :=
                leOfHom X.hom.down
              rw [(val_ne_bot X).choose_spec] at hs
              exact WithBot.coe_le_coe.mp hs
            objOf (fiberRetract k a) (fiberRetract_mem k a ha)
          map {X Y} p :=
            StructuredArrow.homMk (AsSmall.up.map (homOfLE (WithBot.coe_le_coe.mpr (by
              have ha : RotPoset0.bot k ≤ incPoset0 (val_ne_bot X).choose := by
                have hs : (RotPoset0.bot k : RotP) ≤ i₀Map (AsSmall.down.obj X.right) :=
                  leOfHom X.hom.down
                rw [(val_ne_bot X).choose_spec] at hs
                exact WithBot.coe_le_coe.mp hs
              have hb : RotPoset0.bot k ≤ incPoset0 (val_ne_bot Y).choose := by
                have hs : (RotPoset0.bot k : RotP) ≤ i₀Map (AsSmall.down.obj Y.right) :=
                  leOfHom Y.hom.down
                rw [(val_ne_bot Y).choose_spec] at hs
                exact WithBot.coe_le_coe.mp hs
              have hab : (val_ne_bot X).choose ≤ (val_ne_bot Y).choose := by
                have hp : AsSmall.down.obj X.right ≤ AsSmall.down.obj Y.right :=
                  leOfHom p.right.down
                rw [(val_ne_bot X).choose_spec, (val_ne_bot Y).choose_spec] at hp
                exact WithBot.coe_le_coe.mp hp
              exact fiberRetract_mono k _ _ ha hb hab)))) (Subsingleton.elim _ _)
          map_id _ := thin _ _
          map_comp _ _ := thin _ _ }
      let α : F ⟶ 𝟭 SA :=
        { app X := StructuredArrow.homMk (AsSmall.up.map (homOfLE (by
            have ha : RotPoset0.bot k ≤ incPoset0 (val_ne_bot X).choose := by
              have hs : (RotPoset0.bot k : RotP) ≤ i₀Map (AsSmall.down.obj X.right) :=
                leOfHom X.hom.down
              rw [(val_ne_bot X).choose_spec] at hs
              exact WithBot.coe_le_coe.mp hs
            change ((fiberRetract k (val_ne_bot X).choose : SubPoset0) : SubP) ≤
              AsSmall.down.obj X.right
            exact (WithBot.coe_le_coe.mpr (fiberRetract_le k _ ha)).trans_eq
              (val_ne_bot X).choose_spec.symm))) (Subsingleton.elim _ _)
          naturality _ _ _ := thin _ _ }
      let β : F ⟶ (Functor.const SA).obj topObj :=
        { app X := StructuredArrow.homMk (AsSmall.up.map (homOfLE (WithBot.coe_le_coe.mpr (by
            have ha : RotPoset0.bot k ≤ incPoset0 (val_ne_bot X).choose := by
              have hs : (RotPoset0.bot k : RotP) ≤ i₀Map (AsSmall.down.obj X.right) :=
                leOfHom X.hom.down
              rw [(val_ne_bot X).choose_spec] at hs
              exact WithBot.coe_le_coe.mp hs
            exact fiberRetract_le_top k _ ha)))) (Subsingleton.elim _ _)
          naturality _ _ _ := thin _ _ }
      exact isWeaklyContractible_nerve_of_zigzag_const topObj
        ((Zigzag.of_inv α).trans (Zigzag.of_hom β))

private theorem isCofinal_i₁ : IsCofinal (smallNerveMap.{u} i₁Map.monotone.functor) := by
  have hrot : IsIso (smallNerveMap.{u} (orderIsoToHom rotMap).monotone.functor) := by
    refine ⟨smallNerveMap.{u} (orderIsoToHom rotMap.symm).monotone.functor, ?_, ?_⟩
    · change nerveMap (smallFunctor.{u} ((orderIsoToHom rotMap).monotone.functor ⋙
        (orderIsoToHom rotMap.symm).monotone.functor)) = 𝟙 _
      have heq : (orderIsoToHom rotMap).monotone.functor ⋙
          (orderIsoToHom rotMap.symm).monotone.functor = 𝟭 SubP :=
        CategoryTheory.Functor.ext (fun x => rotMap.left_inv x)
          (fun _ _ _ => Subsingleton.elim _ _)
      rw [heq]; rfl
    · change nerveMap (smallFunctor.{u} ((orderIsoToHom rotMap.symm).monotone.functor ⋙
        (orderIsoToHom rotMap).monotone.functor)) = 𝟙 _
      have heq : (orderIsoToHom rotMap.symm).monotone.functor ⋙
          (orderIsoToHom rotMap).monotone.functor = 𝟭 SubP :=
        CategoryTheory.Functor.ext (fun x => rotMap.right_inv x)
          (fun _ _ _ => Subsingleton.elim _ _)
      rw [heq]; rfl
  change IsCofinal (smallNerveMap.{u} (orderIsoToHom rotMap).monotone.functor ≫
    smallNerveMap.{u} i₀Map.monotone.functor)
  exact (isCofinal_of_isIso _).comp isCofinal_i₀

/-! ### Part 2: Embedding `SubP` into `Sq × Sq` and Kan extensions -/

private structure Sq : Type where
  fst : Fin 2
  snd : Fin 2
deriving DecidableEq

private instance : PartialOrder Sq where
  le p q := p.1 ≤ q.1 ∧ p.2 ≤ q.2
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm p q h₁ h₂ := by
    cases p; cases q
    congr
    · exact le_antisymm h₁.1 h₂.1
    · exact le_antisymm h₁.2 h₂.2

private instance : DecidableRel ((· ≤ ·) : Sq → Sq → Prop) :=
  fun p q => inferInstanceAs (Decidable (p.1 ≤ q.1 ∧ p.2 ≤ q.2))

private structure Sq2 : Type where
  fst : Sq
  snd : Sq
deriving DecidableEq

private instance : PartialOrder Sq2 where
  le p q := p.1 ≤ q.1 ∧ p.2 ≤ q.2
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm p q h₁ h₂ := by
    cases p; cases q
    congr
    · exact le_antisymm h₁.1 h₂.1
    · exact le_antisymm h₁.2 h₂.2

private instance : DecidableRel ((· ≤ ·) : Sq2 → Sq2 → Prop) :=
  fun p q => inferInstanceAs (Decidable (p.1 ≤ q.1 ∧ p.2 ≤ q.2))

private def subToSq2 : SubP →o Sq2 where
  toFun
    | ⊥ => ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
    | (.mid 0 : SubPoset0) => ⟨⟨1, 0⟩, ⟨0, 0⟩⟩
    | (.mid 1 : SubPoset0) => ⟨⟨0, 0⟩, ⟨1, 0⟩⟩
    | (.mid 2 : SubPoset0) => ⟨⟨0, 1⟩, ⟨0, 0⟩⟩
    | (.mid 3 : SubPoset0) => ⟨⟨0, 0⟩, ⟨0, 1⟩⟩
    | (.top 0 : SubPoset0) => ⟨⟨1, 0⟩, ⟨1, 0⟩⟩
    | (.top 1 : SubPoset0) => ⟨⟨0, 1⟩, ⟨1, 0⟩⟩
    | (.top 2 : SubPoset0) => ⟨⟨0, 1⟩, ⟨0, 1⟩⟩
    | (.top 3 : SubPoset0) => ⟨⟨1, 0⟩, ⟨0, 1⟩⟩
  monotone' x y := by
    induction x using WithBot.recBotCoe with
    | bot =>
      induction y using WithBot.recBotCoe with
      | bot => intro _; exact le_rfl
      | coe b => intro _; exact ⟨⟨Fin.zero_le _, Fin.zero_le _⟩, ⟨Fin.zero_le _, Fin.zero_le _⟩⟩
    | coe a =>
      induction y using WithBot.recBotCoe with
      | bot => intro h; exact absurd h (not_le_of_gt (WithBot.bot_lt_coe _))
      | coe b =>
        cases a with | mid i => _ | top i => _
        all_goals cases b with | mid j => _ | top j => _
        all_goals revert i j; decide

private theorem subToSq2_le_iff (x y : SubP) : subToSq2 x ≤ subToSq2 y ↔ x ≤ y := by
  induction x using WithBot.recBotCoe with
  | bot =>
    induction y using WithBot.recBotCoe with
    | bot => simp [subToSq2]
    | coe b =>
      simp only [bot_le, iff_true]
      exact ⟨⟨Fin.zero_le _, Fin.zero_le _⟩, ⟨Fin.zero_le _, Fin.zero_le _⟩⟩
  | coe a =>
    induction y using WithBot.recBotCoe with
    | bot => cases a with | mid i => revert i; decide | top i => revert i; decide
    | coe b =>
      cases a with | mid i => _ | top i => _
      all_goals cases b with | mid j => _ | top j => _
      all_goals revert i j; decide

private theorem subToSq2_injective : Function.Injective subToSq2 := fun x y h =>
  le_antisymm ((subToSq2_le_iff x y).mp h.le) ((subToSq2_le_iff y x).mp h.ge)

private abbrev isBaseSq2 (p : Sq2) : Prop := p.1 ≠ ⟨1, 1⟩ ∧ p.2 ≠ ⟨1, 1⟩

private theorem isBaseSq2_iff (p : Sq2) : isBaseSq2 p ↔ ∃ x : SubP, subToSq2 x = p := by
  rcases p with ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
  have hnot (p : Sq2) (hp : ¬ isBaseSq2 p) : ¬ ∃ x : SubP, subToSq2 x = p := by
    rintro ⟨x, rfl⟩
    induction x using WithBot.recBotCoe with
    | bot => exact hp ⟨by decide, by decide⟩
    | coe a =>
      cases a with
      | mid i => fin_cases i <;> exact hp ⟨by decide, by decide⟩
      | top i => fin_cases i <;> exact hp ⟨by decide, by decide⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂
  · exact ⟨fun _ => ⟨⊥, rfl⟩, fun _ => ⟨by decide, by decide⟩⟩
  · exact ⟨fun _ => ⟨(.mid 3 : SubPoset0), rfl⟩, fun _ => ⟨by decide, by decide⟩⟩
  · exact ⟨fun _ => ⟨(.mid 1 : SubPoset0), rfl⟩, fun _ => ⟨by decide, by decide⟩⟩
  · exact ⟨fun h => (h.2 rfl).elim, fun hx => (hnot _ (fun h => h.2 rfl) hx).elim⟩
  · exact ⟨fun _ => ⟨(.mid 2 : SubPoset0), rfl⟩, fun _ => ⟨by decide, by decide⟩⟩
  · exact ⟨fun _ => ⟨(.top 2 : SubPoset0), rfl⟩, fun _ => ⟨by decide, by decide⟩⟩
  · exact ⟨fun _ => ⟨(.top 1 : SubPoset0), rfl⟩, fun _ => ⟨by decide, by decide⟩⟩
  · exact ⟨fun h => (h.2 rfl).elim, fun hx => (hnot _ (fun h => h.2 rfl) hx).elim⟩
  · exact ⟨fun _ => ⟨(.mid 0 : SubPoset0), rfl⟩, fun _ => ⟨by decide, by decide⟩⟩
  · exact ⟨fun _ => ⟨(.top 3 : SubPoset0), rfl⟩, fun _ => ⟨by decide, by decide⟩⟩
  · exact ⟨fun _ => ⟨(.top 0 : SubPoset0), rfl⟩, fun _ => ⟨by decide, by decide⟩⟩
  · exact ⟨fun h => (h.2 rfl).elim, fun hx => (hnot _ (fun h => h.2 rfl) hx).elim⟩
  · exact ⟨fun h => (h.1 rfl).elim, fun hx => (hnot _ (fun h => h.1 rfl) hx).elim⟩
  · exact ⟨fun h => (h.1 rfl).elim, fun hx => (hnot _ (fun h => h.1 rfl) hx).elim⟩
  · exact ⟨fun h => (h.1 rfl).elim, fun hx => (hnot _ (fun h => h.1 rfl) hx).elim⟩
  · exact ⟨fun h => (h.1 rfl).elim, fun hx => (hnot _ (fun h => h.1 rfl) hx).elim⟩

private def rotSq2 : Sq2 ≃o Sq2 where
  toFun p := ⟨⟨p.2.2, p.2.1⟩, p.1⟩
  invFun p := ⟨p.2, ⟨p.1.2, p.1.1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    rcases p with ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
    rcases q with ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      fin_cases c₁ <;> fin_cases c₂ <;> fin_cases d₁ <;> fin_cases d₂ <;> decide

private theorem rotSq2_comp_subToSq2 (x : SubP) :
    rotSq2 (subToSq2 x) = subToSq2 (rotMap x) := by
  induction x using WithBot.recBotCoe with
  | bot => rfl
  | coe a =>
    cases a with
    | mid i => fin_cases i <;> rfl
    | top i => fin_cases i <;> rfl

/-- Embedding of `WithTop SubP` into `Sq2` sending `⊤` to `⟨⟨1,1⟩, ⟨1,1⟩⟩`. -/
private def coneSubToSq2 : WithTop SubP →o Sq2 where
  toFun
    | ⊤ => ⟨⟨1, 1⟩, ⟨1, 1⟩⟩
    | (x : SubP) => subToSq2 x
  monotone' x y h := by
    cases x with
    | top =>
      cases y with
      | top => exact le_rfl
      | coe b => exact absurd h (not_le_of_gt (WithTop.coe_lt_top b))
    | coe a =>
      cases y with
      | top => exact ⟨⟨Fin.le_last _, Fin.le_last _⟩, ⟨Fin.le_last _, Fin.le_last _⟩⟩
      | coe b => exact subToSq2.monotone (WithTop.coe_le_coe.mp h)

private theorem rotSq2_comp_coneSubToSq2 (x : WithTop SubP) :
    rotSq2 (coneSubToSq2 x) = coneSubToSq2 (WithTop.map rotMap x) := by
  cases x with
  | top => rfl
  | coe a => exact rotSq2_comp_subToSq2 a

/-! ### Part 3: Nerves of `Sq` and `Sq2`, and Kan extension recognition -/

private def uliftToAsSmall (α : Type) [Preorder α] : ULift.{u} α ⥤ AsSmall.{u} α where
  obj x := AsSmall.up.obj x.down
  map f := AsSmall.up.map (homOfLE (ULift.up_le.mp (leOfHom f)))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private instance (α : Type) [Preorder α] : (uliftToAsSmall.{u} α).Full :=
  ⟨fun f => ⟨homOfLE (ULift.up_le.mpr (leOfHom f.down)), Subsingleton.elim _ _⟩⟩

private instance (α : Type) [Preorder α] : (uliftToAsSmall.{u} α).Faithful :=
  ⟨fun _ => Subsingleton.elim _ _⟩

private noncomputable def nerveUliftIsoSmall (α : Type) [Preorder α] :
    nerve (ULift.{u} α) ≅ smallNerve.{u} α :=
  have : IsIso (nerveMap (uliftToAsSmall.{u} α)) :=
    isIso_nerveMap _ ⟨fun _ _ h => ULift.ext (congrArg ULift.down h), fun x => ⟨⟨ULift.down x⟩, rfl⟩⟩
  asIso (nerveMap (uliftToAsSmall.{u} α))

private noncomputable def fin2Iso : smallNerve.{u} (Fin 2) ≅ (Δ[1] : SSet.{u}) :=
  (nerveUliftIsoSmall.{u} (Fin 2)).symm ≪≫ (stdSimplex.isoNerve.{u} 1).symm

private theorem fin2Iso_hom_app (i : Fin 2) :
    fin2Iso.{u}.hom.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj i)) = stdSimplex.obj₀Equiv.symm i := by
  apply (ConcreteCategory.bijective_of_isIso (fin2Iso.{u}.inv.app (op ⦋0⦌))).1
  have hcancel : fin2Iso.{u}.inv.app (op ⦋0⦌)
      (fin2Iso.{u}.hom.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj i))) =
      nerveVertex (AsSmall.up.obj i) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app fin2Iso.{u}.hom_inv_id (op ⦋0⦌)) _
  rw [hcancel]
  fin_cases i <;> exact ComposableArrows.ext₀ rfl

private def sqPosetToSq : SquarePoset.{u} ⥤ AsSmall.{u} Sq where
  obj p := AsSmall.up.obj ⟨p.down.1, p.down.2⟩
  map f := AsSmall.up.map (homOfLE (by
    have h := ULift.up_le.{u, 0}.mp (leOfHom f)
    exact ⟨h.1, h.2⟩))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private instance : sqPosetToSq.{u}.Full :=
  ⟨fun {X Y} f => by
    rcases X with ⟨X⟩; rcases Y with ⟨Y⟩
    exact ⟨homOfLE (ULift.up_le.mpr (show X ≤ Y from ⟨(leOfHom f.down).1, (leOfHom f.down).2⟩)),
      Subsingleton.elim _ _⟩⟩

private instance : sqPosetToSq.{u}.Faithful :=
  ⟨fun _ => Subsingleton.elim _ _⟩

private noncomputable def sqIsoSmall : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅ smallNerve.{u} Sq :=
  have : IsIso (nerveMap sqPosetToSq.{u}) :=
    isIso_nerveMap _ ⟨fun _ _ h => ULift.ext (Prod.ext
      (congrArg (fun x : AsSmall.{u} Sq => (ULift.down x).1) h)
      (congrArg (fun x : AsSmall.{u} Sq => (ULift.down x).2) h)),
      fun x => ⟨⟨((ULift.down x).1, (ULift.down x).2)⟩, rfl⟩⟩
  squareIsoNerve.{u} ≪≫ asIso (nerveMap sqPosetToSq.{u})

private def prodSqToSq2 : SquarePoset.{u} × SquarePoset.{u} ⥤ AsSmall.{u} Sq2 where
  obj p := AsSmall.up.obj ⟨⟨p.1.down.1, p.1.down.2⟩, ⟨p.2.down.1, p.2.down.2⟩⟩
  map f := AsSmall.up.map (homOfLE (by
    have h1 := ULift.up_le.{u, 0}.mp (leOfHom f.1)
    have h2 := ULift.up_le.{u, 0}.mp (leOfHom f.2)
    exact ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private instance : prodSqToSq2.{u}.Full :=
  ⟨fun {X Y} f => by
    rcases X with ⟨⟨X₁⟩, ⟨X₂⟩⟩; rcases Y with ⟨⟨Y₁⟩, ⟨Y₂⟩⟩
    exact ⟨(homOfLE (ULift.up_le.mpr (show X₁ ≤ Y₁ from ⟨(leOfHom f.down).1.1, (leOfHom f.down).1.2⟩)),
      homOfLE (ULift.up_le.mpr (show X₂ ≤ Y₂ from ⟨(leOfHom f.down).2.1, (leOfHom f.down).2.2⟩))),
      Subsingleton.elim _ _⟩⟩

private instance : prodSqToSq2.{u}.Faithful :=
  ⟨fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

private def sqProdNerveIso :
    nerve (SquarePoset.{u} × SquarePoset.{u}) ≅ nerve SquarePoset.{u} ⊗ nerve SquarePoset.{u} where
  hom := CartesianMonoidalCategory.lift
    (nerveMap (CategoryTheory.Prod.fst SquarePoset.{u} SquarePoset.{u}))
    (nerveMap (CategoryTheory.Prod.snd SquarePoset.{u} SquarePoset.{u}))
  inv :=
    { app _ := ↾fun p => CategoryTheory.Functor.prod' p.1 p.2
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
        CategoryTheory.Functor.ext (fun _ => rfl)
          (fun _ _ _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
  hom_inv_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => rfl)
      (fun _ _ _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
        CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _))
    · exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
        CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _))

private noncomputable def sq2IsoSmall :
    ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅ smallNerve.{u} Sq2 :=
  have : IsIso (nerveMap prodSqToSq2.{u}) :=
    isIso_nerveMap _ ⟨fun _ _ h => Prod.ext
      (ULift.ext (Prod.ext (congrArg (fun x : AsSmall.{u} Sq2 => (ULift.down x).1.1) h)
        (congrArg (fun x : AsSmall.{u} Sq2 => (ULift.down x).1.2) h)))
      (ULift.ext (Prod.ext (congrArg (fun x : AsSmall.{u} Sq2 => (ULift.down x).2.1) h)
        (congrArg (fun x : AsSmall.{u} Sq2 => (ULift.down x).2.2) h))),
      fun x => ⟨(⟨((ULift.down x).1.1, (ULift.down x).1.2)⟩,
        ⟨((ULift.down x).2.1, (ULift.down x).2.2)⟩), rfl⟩⟩
  (squareIsoNerve.{u} ⊗ᵢ squareIsoNerve.{u}) ≪≫
    sqProdNerveIso.{u}.symm ≪≫ asIso (nerveMap prodSqToSq2.{u})

private theorem sqIsoSmall_hom_app (i j : Fin 2) :
    sqIsoSmall.{u}.hom.app (op ⦋0⦌) (squareShapeVertex i j) =
      nerveVertex (AsSmall.up.obj (⟨i, j⟩ : Sq)) :=
  ComposableArrows.ext₀ (by
    fin_cases i <;> fin_cases j <;> rfl)

private theorem sq2IsoSmall_hom_app (a₁ a₂ b₁ b₂ : Fin 2) :
    sq2IsoSmall.{u}.hom.app (op ⦋0⦌) (squareShapeVertex a₁ a₂, squareShapeVertex b₁ b₂) =
      nerveVertex (AsSmall.up.obj (⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ : Sq2)) := by
  have h1 : sqProdNerveIso.{u}.hom.app (op ⦋0⦌)
      (nerveVertex (⟨(a₁, a₂)⟩, ⟨(b₁, b₂)⟩)) =
      (squareIsoNerve.{u}.hom.app (op ⦋0⦌) (squareShapeVertex a₁ a₂),
        squareIsoNerve.{u}.hom.app (op ⦋0⦌) (squareShapeVertex b₁ b₂)) := by
    apply Prod.ext
    · exact ComposableArrows.ext₀ (by fin_cases a₁ <;> fin_cases a₂ <;> rfl)
    · exact ComposableArrows.ext₀ (by fin_cases b₁ <;> fin_cases b₂ <;> rfl)
  have h2 : sqProdNerveIso.{u}.inv.app (op ⦋0⦌)
      (squareIsoNerve.{u}.hom.app (op ⦋0⦌) (squareShapeVertex a₁ a₂),
        squareIsoNerve.{u}.hom.app (op ⦋0⦌) (squareShapeVertex b₁ b₂)) =
      nerveVertex (⟨(a₁, a₂)⟩, ⟨(b₁, b₂)⟩) := by
    rw [← h1]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app sqProdNerveIso.{u}.hom_inv_id (op ⦋0⦌)) _
  change (nerveMap prodSqToSq2.{u}).app (op ⦋0⦌)
    (sqProdNerveIso.{u}.inv.app (op ⦋0⦌)
      (squareIsoNerve.{u}.hom.app (op ⦋0⦌) (squareShapeVertex a₁ a₂),
        squareIsoNerve.{u}.hom.app (op ⦋0⦌) (squareShapeVertex b₁ b₂))) = _
  rw [h2]
  exact ComposableArrows.ext₀ rfl

private theorem smallNerve_hom_ext {P : Type} [PartialOrder P] {K : SSet.{u}}
    {f g : K ⟶ smallNerve.{u} P} (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) :
    f = g := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CategoryTheory.Functor.ext (fun k => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  let ι : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k
  have hf := ConcreteCategory.congr_hom (f.naturality ι.op) x
  have hg := ConcreteCategory.congr_hom (g.naturality ι.op) x
  exact congrArg (fun F : (smallNerve.{u} P) _⦋0⦌ => F.obj 0)
    (hf.symm.trans ((h (K.map ι.op x)).trans hg))

private theorem sq2_hom_ext {K : SSet.{u}}
    {f g : K ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1])}
    (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply (cancel_mono sq2IsoSmall.{u}.hom).mp
  exact smallNerve_hom_ext fun x => congrArg (sq2IsoSmall.{u}.hom.app (op ⦋0⦌)) (h x)

/-- Left Kan extension on `Sq` from `· ≠ ⟨1,1⟩` at `⟨1,1⟩` is equivalent to being a pushout
square. -/
private theorem isLeftKanAt_sq_iff_isPushoutSquare {C : SSet.{u}} [C.Quasicategory]
    (F : smallNerve.{u} Sq ⟶ C) :
    IsLeftKanAt (· ≠ ⟨1, 1⟩) F ⟨1, 1⟩ ↔ IsPushoutSquare (sqIsoSmall.{u}.hom ≫ F) := by
  let RevSq : Type u := (ULift.{u} Sq)ᵒᵈ
  let unrev : RevSqᵒᵖ ⥤ AsSmall.{u} Sq :=
    { obj x := AsSmall.up.obj (OrderDual.ofDual x.unop).down
      map {x y} f := AsSmall.up.map (homOfLE (by
        have h : OrderDual.ofDual x.unop ≤ OrderDual.ofDual y.unop := leOfHom f.unop
        exact h))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  have : unrev.Full := ⟨fun {x y} f => by
    have hf : (OrderDual.ofDual x.unop).down ≤ (OrderDual.ofDual y.unop).down := leOfHom f.down
    exact ⟨(homOfLE (show y.unop ≤ x.unop from ULift.up_le.{u, 0}.mpr hf)).op,
      Subsingleton.elim _ _⟩⟩
  have : unrev.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have : IsIso (nerveMap unrev) :=
    isIso_nerveMap _ ⟨fun _ _ h => Opposite.unop_injective (OrderDual.ofDual_inj.mp
      (ULift.ext (congrArg ULift.down h))), fun x => ⟨op (OrderDual.toDual ⟨ULift.down x⟩), rfl⟩⟩
  let e : nerve RevSqᵒᵖ ≅ smallNerve.{u} Sq := asIso (nerveMap unrev)
  let Q : RevSq → Prop := fun x => (OrderDual.ofDual x).down ≠ ⟨1, 1⟩
  have hL : IsPointwiseLeftKan (posetObjProp Q) (e.hom ≫ F) ↔
      IsPointwiseLeftKan (smallProperty (· ≠ ⟨1, 1⟩)) F := by
    have hprop : posetObjProp Q =
        (smallProperty (· ≠ ⟨1, 1⟩)).inverseImage (SSet.mapHomotopyCategory e.hom) := by
      funext x
      obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
      exact propext Iff.rfl
    rw [hprop]
    exact isPointwiseLeftKan_iso_comp_iff e (smallProperty (· ≠ ⟨1, 1⟩)) F
  have hsq : IsPointwiseLeftKan (posetObjProp Q) (e.hom ≫ F) ↔
      IsPushoutSquare (sqIsoSmall.{u}.hom ≫ F) := by
    rw [isPointwiseLeftKan_posetObjProp_iff]
    let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve RevSqᵒᵖ := sqIsoSmall.{u}.hom ≫ e.inv
    have hσ : σ ≫ e.hom ≫ F = sqIsoSmall.{u}.hom ≫ F := by simp [σ]
    have hσv (i j : Fin 2) : σ.app (op ⦋0⦌) (squareShapeVertex i j) =
        posetOpVertex (OrderDual.toDual (⟨⟨i, j⟩⟩ : ULift.{u} Sq)) := by
      apply (ConcreteCategory.bijective_of_isIso (e.hom.app (op ⦋0⦌))).1
      change (σ ≫ e.hom).app (op ⦋0⦌) (squareShapeVertex i j) = _
      simp only [σ, Category.assoc, Iso.inv_hom_id, Category.comp_id, sqIsoSmall_hom_app]
      exact ComposableArrows.ext₀ rfl
    have hcov : ∀ a : RevSq, OrderDual.toDual ⟨⟨1, 1⟩⟩ ≤ a → Q a →
        OrderDual.toDual ⟨⟨1, 0⟩⟩ ≤ a ∨ OrderDual.toDual ⟨⟨0, 1⟩⟩ ≤ a := by
      intro a _ ha
      obtain ⟨⟨a₁, a₂⟩, ha_eq⟩ : ∃ x : Sq, OrderDual.ofDual a = ULift.up x :=
        ⟨(OrderDual.ofDual a).down, rfl⟩
      have ha' : a = OrderDual.toDual (ULift.up ⟨a₁, a₂⟩) :=
        OrderDual.ofDual_inj.mp ha_eq
      subst ha'
      fin_cases a₁ <;> fin_cases a₂
      · left; exact ULift.up_le.{u, 0}.mpr ⟨by decide, by decide⟩
      · right; exact ULift.up_le.{u, 0}.mpr ⟨by decide, by decide⟩
      · left; exact ULift.up_le.{u, 0}.mpr ⟨by decide, by decide⟩
      · exact (ha rfl).elim
    have hsup : ∀ a : RevSq, Q a → OrderDual.toDual ⟨⟨1, 0⟩⟩ ≤ a →
        OrderDual.toDual ⟨⟨0, 1⟩⟩ ≤ a → OrderDual.toDual ⟨⟨0, 0⟩⟩ ≤ a := by
      intro a _ h₁ h₂
      obtain ⟨⟨a₁, a₂⟩, ha_eq⟩ : ∃ x : Sq, OrderDual.ofDual a = ULift.up x :=
        ⟨(OrderDual.ofDual a).down, rfl⟩
      have ha' : a = OrderDual.toDual (ULift.up ⟨a₁, a₂⟩) :=
        OrderDual.ofDual_inj.mp ha_eq
      subst ha'
      have h1' : (⟨a₁, a₂⟩ : Sq) ≤ ⟨1, 0⟩ := ULift.up_le.{u, 0}.mp h₁
      have h2' : (⟨a₁, a₂⟩ : Sq) ≤ ⟨0, 1⟩ := ULift.up_le.{u, 0}.mp h₂
      exact ULift.up_le.{u, 0}.mpr ⟨h2'.1, h1'.2⟩
    have hiff := isColimitDiagram_posetCocone_iff_isPushoutSquare (Q := Q) (e.hom ≫ F)
      (σ := σ) (t := OrderDual.toDual (ULift.up (⟨0, 0⟩ : Sq)))
      (x := OrderDual.toDual (ULift.up (⟨1, 0⟩ : Sq)))
      (y := OrderDual.toDual (ULift.up (⟨0, 1⟩ : Sq)))
      (w := OrderDual.toDual (ULift.up (⟨1, 1⟩ : Sq)))
      (hσv 0 0) (hσv 1 0) (hσv 0 1) (hσv 1 1)
      (ULift.up_le.{u, 0}.mpr (show (⟨0, 0⟩ : Sq) ≤ ⟨1, 0⟩ from ⟨by decide, by decide⟩))
      (ULift.up_le.{u, 0}.mpr (show (⟨0, 0⟩ : Sq) ≤ ⟨0, 1⟩ from ⟨by decide, by decide⟩))
      (ULift.up_le.{u, 0}.mpr (show (⟨1, 0⟩ : Sq) ≤ ⟨1, 1⟩ from ⟨by decide, by decide⟩))
      (ULift.up_le.{u, 0}.mpr (show (⟨0, 1⟩ : Sq) ≤ ⟨1, 1⟩ from ⟨by decide, by decide⟩))
      (by decide) (by decide) (by decide) hcov hsup
    rw [hσ] at hiff
    constructor
    · intro h
      exact hiff.mp (h (OrderDual.toDual (ULift.up (⟨1, 1⟩ : Sq))) (not_not.mpr rfl))
    · intro h w hw
      obtain rfl : w = OrderDual.toDual (ULift.up (⟨1, 1⟩ : Sq)) :=
        OrderDual.ofDual_inj.mp (ULift.ext (not_not.mp hw))
      exact hiff.mpr h
  rw [← hsq, hL, isPointwiseLeftKan_iff_isLeftKanAt_of_not]
  exact ⟨fun h d hd => by obtain rfl : d = ⟨1, 1⟩ := not_not.mp hd; exact h,
    fun h => h ⟨1, 1⟩ (not_not.mpr rfl)⟩

private theorem isPushoutSquare_of_forall_isZero {C : SSet.{u}} [C.Quasicategory]
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h : ∀ v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌, IsZero C (σ.app (op ⦋0⦌) v)) :
    IsPushoutSquare σ := by
  have : C.op.Quasicategory := quasicategory_op
  refine (isPullbackSquare_oppositeSquare_iff σ).mp ?_
  rw [IsPullbackSquare]
  refine isLimitDiagram_of_forall_isFinal _ fun v => ?_
  let u := SSet.opObjEquiv (((horn22LeftConeIsoSquare.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
    (squareOpIso.{u}).inv).app (op ⦋0⦌) v))
  have hv : (horn22LeftConeIsoSquare.hom ≫ oppositeSquare σ).app (op ⦋0⦌) v =
      SSet.opObjEquiv.symm (σ.app (op ⦋0⦌) u) := by
    dsimp only [oppositeSquare, u]
    change (SSet.opFunctor.map σ).app (op ⦋0⦌)
      (((horn22LeftConeIsoSquare.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
        (squareOpIso.{u}).inv).app (op ⦋0⦌) v)) = _
    rw [← Equiv.symm_apply_apply SSet.opObjEquiv
      (((horn22LeftConeIsoSquare.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
        (squareOpIso.{u}).inv).app (op ⦋0⦌) v))]
    rfl
  change IsFinal C.op ((horn22LeftConeIsoSquare.hom ≫ oppositeSquare σ).app (op ⦋0⦌) v)
  rw [hv]
  exact ((isZero_op_iff _).mpr (h u)).2

private def fixSnd (b : Sq) : Sq →o Sq2 where
  toFun a := ⟨a, b⟩
  monotone' _ _ h := ⟨h, le_rfl⟩

private def fixFst (a : Sq) : Sq →o Sq2 where
  toFun b := ⟨a, b⟩
  monotone' _ _ h := ⟨le_rfl, h⟩

private theorem isPointwiseLeftKan_sq2 {C : SSet.{u}} [C.Quasicategory]
    (M : smallNerve.{u} Sq2 ⟶ C)
    (hrow : ∀ b : Sq, b ≠ ⟨1, 1⟩ →
      IsPushoutSquare (sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd b).monotone.functor ≫ M))
    (hcol : ∀ a : Sq,
      IsPushoutSquare (sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst a).monotone.functor ≫ M)) :
    IsPointwiseLeftKan (smallProperty isBaseSq2) M := by
  let P₁ : ObjectProperty Sq2 := fun p => p.2 ≠ ⟨1, 1⟩
  have hle : isBaseSq2 ≤ P₁ := fun _ hp => hp.2
  rw [← isPointwiseLeftKan_smallProperty_iff_of_le hle]
  · rw [isPointwiseLeftKan_iff_isLeftKanAt_of_not]
    intro d hd
    have hd2 : d.2 = ⟨1, 1⟩ := not_not.mp hd
    rcases d with ⟨a, b⟩
    dsimp only at hd2
    subst hd2
    refine (isLeftKanAt_comp_iff (r := (fixFst a).monotone.functor)
      (P' := (· ≠ ⟨1, 1⟩)) (P := P₁) (e := ⟨1, 1⟩) (fun _ hz => hz) (fun y hy f => ?_) M).mp ?_
    · have hf : y ≤ ⟨a, ⟨1, 1⟩⟩ := leOfHom f
      refine ⟨y.2, hy, homOfLE ⟨hf.1, le_rfl⟩, homOfLE ⟨Fin.le_last _, Fin.le_last _⟩,
        Subsingleton.elim _ _, fun z' _ g' _ _ =>
          ⟨homOfLE (leOfHom g').2, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
            fun _ _ => Subsingleton.elim _ _⟩⟩
    · exact (isLeftKanAt_sq_iff_isPushoutSquare _).mpr (hcol a)
  · intro d hd1
    by_cases hd0 : isBaseSq2 d
    · exact isLeftKanAt_of_property M hd0
    · rcases d with ⟨a, b⟩
      have ha : a = ⟨1, 1⟩ := by
        by_contra h
        exact hd0 ⟨h, hd1⟩
      subst ha
      refine (isLeftKanAt_comp_iff (r := (fixSnd b).monotone.functor)
        (P' := (· ≠ ⟨1, 1⟩)) (P := isBaseSq2) (e := ⟨1, 1⟩) (fun _ hz => ⟨hz, hd1⟩)
        (fun y hy f => ?_) M).mp ?_
      · have hf : y ≤ ⟨⟨1, 1⟩, b⟩ := leOfHom f
        refine ⟨y.1, hy.1, homOfLE ⟨le_rfl, hf.2⟩, homOfLE ⟨Fin.le_last _, Fin.le_last _⟩,
          Subsingleton.elim _ _, fun z' _ g' _ _ =>
            ⟨homOfLE (leOfHom g').1, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
              fun _ _ => Subsingleton.elim _ _⟩⟩
      · exact (isLeftKanAt_sq_iff_isPushoutSquare _).mpr (hrow b hd1)

/-! ### Part 4: Rotation acts as the identity on the double suspension -/

private def incSubTop : SubP →o WithTop SubP where
  toFun x := (x : WithTop SubP)
  monotone' _ _ h := WithTop.coe_le_coe.mpr h

private def incRotTop : RotP →o WithTop RotP where
  toFun x := (x : WithTop RotP)
  monotone' _ _ h := WithTop.coe_le_coe.mpr h

private def i₀Top : WithTop SubP →o WithTop RotP := withTopMap i₀Map

private def rotTop : WithTop SubP ≃o WithTop SubP where
  toFun := WithTop.map rotMap
  invFun := WithTop.map rotMap.symm
  left_inv x := by
    induction x using WithTop.recTopCoe with
    | top => rfl
    | coe a => exact congrArg (↑· : SubP → WithTop SubP) (rotMap.left_inv a)
  right_inv x := by
    induction x using WithTop.recTopCoe with
    | top => rfl
    | coe a => exact congrArg (↑· : SubP → WithTop SubP) (rotMap.right_inv a)
  map_rel_iff' {x y} := by
    induction x using WithTop.recTopCoe with
    | top =>
      induction y using WithTop.recTopCoe with
      | top => simp [WithTop.map]
      | coe b =>
        simp only [not_le_of_gt (WithTop.coe_lt_top b), iff_false]
        change ¬ ((⊤ : WithTop SubP) ≤ (rotMap b : WithTop SubP))
        exact not_le_of_gt (WithTop.coe_lt_top _)
    | coe a =>
      induction y using WithTop.recTopCoe with
      | top =>
        simp only [le_top, iff_true]
        change (rotMap a : WithTop SubP) ≤ (⊤ : WithTop SubP)
        exact le_top
      | coe b => exact WithTop.coe_le_coe.trans (rotMap.map_rel_iff.trans WithTop.coe_le_coe.symm)

private def i₁Top : WithTop SubP →o WithTop RotP := i₀Top.comp (orderIsoToHom rotTop)

private def mTop : WithTop SubP →o WithTop RotP := withTopMap mMap

private theorem mTop_le_i₀Top (x : WithTop SubP) : mTop x ≤ i₀Top x := by
  induction x using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe a => exact WithTop.coe_le_coe.mpr (mMap_le_i₀ a)

private theorem mTop_le_i₁Top (x : WithTop SubP) : mTop x ≤ i₁Top x := by
  induction x using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe a => exact WithTop.coe_le_coe.mpr (mMap_le_i₁ a)

private theorem isPointwiseRightKan_of_final_tail {C : SSet.{u}} [C.Quasicategory]
    (G : smallNerve.{u} SubP ⟶ C)
    (hG : ∀ x : SubP, x ≠ ⊥ → IsFinal C (G.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj x)))) :
    IsPointwiseRightKan (smallProperty (· = (⊥ : SubP))) G := by
  rw [isPointwiseRightKan_iff_forall]
  intro d hd
  have hne : ULift.down d ≠ (⊥ : SubP) := hd
  let P := smallProperty.{u} (· = (⊥ : SubP))
  have hempty : IsEmpty (StructuredArrow d (objectsOf P).ι) := by
    refine ⟨fun s => ?_⟩
    have hle : ULift.down d ≤ ULift.down s.right.obj := leOfHom s.hom.down
    have hbot : ULift.down s.right.obj = ⊥ := s.right.property
    rw [hbot] at hle
    exact hne (le_bot_iff.mp hle)
  let e1 : nerve (StructuredArrow d (objectsOf P).ι) ≅
      pullback (nerveMap (objectsOf P).ι)
        (simplicialUndercategoryProjection (SSet.const (nerveVertex d) : (Δ[0] : SSet.{u}) ⟶ _)) :=
    nerveStructuredArrowIso (objectsOf P).ι d
  let e2 : pullback (nerveMap (objectsOf P).ι)
        (simplicialUndercategoryProjection (SSet.const (nerveVertex d) : (Δ[0] : SSet.{u}) ⟶ _)) ≅
      relativeCoLink (fullSubcategory (smallNerve.{u} SubP) P).ι (SSet.const (nerveVertex d)) :=
    pullbackSymmetry _ _ ≪≫
      asIso (pullback.map _ _ _ _ (𝟙 _) (nerveToFullSubcategory P) (𝟙 _)
        (by simp) (by rw [Category.comp_id, nerveToFullSubcategory_ι]))
  have hInitNerve : Limits.IsInitial (nerve (StructuredArrow d (objectsOf P).ι)) :=
    Limits.IsInitial.ofUniqueHom
      (fun _ => { app _ := ↾fun s => (hempty.false (s.obj 0)).elim
                  naturality _ _ _ := by ext s; exact (hempty.false (s.obj 0)).elim })
      (fun _ _ => by ext _ s; exact (hempty.false (s.obj 0)).elim)
  have hInitLink : Limits.IsInitial (rightCommaLink P (nerveVertex d)) := by
    unfold rightCommaLink
    rw [SSet.yonedaEquiv_symm_zero]
    exact Limits.IsInitial.ofIso hInitNerve (e1 ≪≫ e2)
  rw [isLimitDiagram_iff_isFinal_of_isInitial hInitLink]
  have hapex : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ inducedRightCommaCone P G (nerveVertex d)) =
      G.app (op ⦋0⦌) (nerveVertex d) := by
    change SSet.yonedaEquiv ((simplicialJoinInl _ _ ≫ _) ≫ G) = _
    rw [coLinkEvaluation_inl, SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.yonedaEquiv_const]
  rw [hapex]
  exact hG (ULift.down d) hne

private theorem comp_evalAtVertex_of_pre_const {A B C : SSet.{u}}
    (g : A ⟶ B) (a : A _⦋0⦌) (b : B _⦋0⦌) (hg : g.app (op ⦋0⦌) a = b)
    (M : B ⟶ C) (e : (Δ[1] : SSet.{u}) ⟶ (ihom B).obj C)
    (he : e ≫ (pre g).app C = SSet.const (functionSpaceVertexEquiv A C (g ≫ M))) :
    lift (SSet.const b) (𝟙 Δ[1]) ≫ uncurry e = SSet.const (M.app (op ⦋0⦌) b) := by
  have h2 := congrArg (· ≫ evalAtVertex a C) he
  rw [Category.assoc, pre_app_comp_evalAtVertex, SSet.const_comp,
    evalAtVertex_app_functionSpaceVertexEquiv] at h2
  have hval : (g ≫ M).app (op ⦋0⦌) a = M.app (op ⦋0⦌) b := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hg]
  rw [hg, hval] at h2
  exact (comp_evalAtVertex b e).symm.trans h2

private theorem exists_homotopy_base_to_pi {C : SSet.{u}} [C.Quasicategory]
    (M₀ F₀ : smallNerve.{u} SubP ⟶ C)
    (hbot : M₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) =
      F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))))
    (hM : ∀ x : SubP, x ≠ ⊥ → IsFinal C (M₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj x))))
    (hF : ∀ x : SubP, x ≠ ⊥ → IsFinal C (F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj x)))) :
    ∃ H : SSet.Homotopy M₀ F₀,
      natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) =
        eqToHom (congrArg mk hbot) ∧
      IsIso (natTransHom H) := by
  let j : Discrete PUnit.{1} ⥤ SubP :=
    { obj _ := ⊥
      map _ := 𝟙 ⊥
      map_id _ := rfl
      map_comp _ _ := Subsingleton.elim _ _ }
  have : j.Full := ⟨fun {X Y} _ => ⟨by rcases X with ⟨⟨⟩⟩; rcases Y with ⟨⟨⟩⟩; exact 𝟙 _,
    Subsingleton.elim _ _⟩⟩
  have : j.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hj : IsFullInclusion (smallFunctor.{u} j) (smallProperty (· = (⊥ : SubP))) :=
    isFullInclusion_smallFunctor (fun _ _ _ => Subsingleton.elim _ _)
      (fun d => ⟨fun hd => ⟨⟨PUnit.unit⟩, hd.symm⟩, fun ⟨_, ha⟩ => ha.symm⟩)
  let R : (smallNerve.{u} SubP ⟶ C) → Prop :=
    fun G => IsPointwiseRightKan (smallProperty (· = (⊥ : SubP))) G
  have htriv : trivialKanFibrations (HigherToposTheory.FiniteLimitColimit.restrictFunctors
      (E := C) (smallNerveMap.{u} j) (P := R) (Q := fun _ => True) (fun _ _ => trivial)) := by
    refine hj.trivialKanFibrations_restrictFunctors_right
      (fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩)
      fun G _ d hd => ?_
    have hne : ULift.down d ≠ (⊥ : SubP) := hd
    let emp : Type u := Discrete PEmpty.{u + 1}
    let L : emp ⥤ StructuredArrow d (smallFunctor.{u} j) :=
      { obj x := PEmpty.elim x.as
        map {x} _ := PEmpty.elim x.as
        map_id x := PEmpty.elim x.as
        map_comp {x} _ _ := PEmpty.elim x.as }
    have hL : HasTerminalFactorizations (smallProperty (· = (⊥ : SubP))) L := by
      intro x hx f
      have hle : ULift.down d ≤ ULift.down x := leOfHom f.down
      have hbot' : ULift.down x = ⊥ := hx
      rw [hbot'] at hle
      exact (hne (le_bot_iff.mp hle)).elim
    have hInit : Limits.IsInitial (nerve emp) :=
      Limits.IsInitial.ofUniqueHom
        (fun _ => { app _ := ↾fun s => PEmpty.elim (s.obj 0).as
                    naturality _ _ _ := by ext s; exact PEmpty.elim (s.obj 0).as })
        (fun _ _ => by ext _ s; exact PEmpty.elim (s.obj 0).as)
    obtain ⟨t, ht⟩ : ∃ t, IsFinal C t := ⟨_, hF ((SubPoset0.mid 0 : SubPoset0) : SubP) (by simp)⟩
    refine ⟨emp, inferInstance, L, hL, SSet.const t, hInit.hom_ext _ _, ?_⟩
    rw [isLimitDiagram_iff_isFinal_of_isInitial hInit, SSet.comp_const, SSet.yonedaEquiv_const]
    exact ht
  -- Lift the constant edge at `M₀|_{⊥} = F₀|_{⊥}` along the trivial Kan fibration.
  have hres : smallNerveMap.{u} j ≫ M₀ = smallNerveMap.{u} j ≫ F₀ := by
    have hobj_sub : ∀ a b : AsSmall.{u} (Discrete PUnit.{1}), a = b := fun a b => by
      rcases a with ⟨⟨⟨⟩⟩⟩; rcases b with ⟨⟨⟨⟩⟩⟩; rfl
    have hhom_sub : ∀ (a b : AsSmall.{u} (Discrete PUnit.{1})) (f g : a ⟶ b), f = g := fun a b f g => by
      rcases f with ⟨⟨⟨_⟩⟩⟩; rcases g with ⟨⟨⟨_⟩⟩⟩; rfl
    let hpt : smallNerve.{u} (Discrete PUnit.{1}) ≅ (Δ[0] : SSet.{u}) :=
      { hom := stdSimplex.isTerminalObj₀.from _
        inv := SSet.const (nerveVertex (AsSmall.up.obj ⟨PUnit.unit⟩))
        hom_inv_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
          CategoryTheory.Functor.ext (fun _ => hobj_sub _ _) (fun _ _ _ => hhom_sub _ _ _ _))
        inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
    calc smallNerveMap.{u} j ≫ M₀
        = (hpt.hom ≫ hpt.inv) ≫ smallNerveMap.{u} j ≫ M₀ := by rw [hpt.hom_inv_id, Category.id_comp]
      _ = hpt.hom ≫ (hpt.inv ≫ smallNerveMap.{u} j ≫ M₀) := by rw [Category.assoc]
      _ = hpt.hom ≫ (hpt.inv ≫ smallNerveMap.{u} j ≫ F₀) := by
            congr 1
            dsimp only [hpt]
            have hj0 : (smallNerveMap.{u} j).app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ⟨PUnit.unit⟩)) =
                nerveVertex (AsSmall.up.obj (⊥ : SubP)) := ComposableArrows.ext₀ rfl
            rw [← Category.assoc, ← Category.assoc, SSet.const_comp, SSet.const_comp,
              SSet.const_comp, hj0]
            exact congrArg SSet.const hbot
      _ = (hpt.hom ≫ hpt.inv) ≫ smallNerveMap.{u} j ≫ F₀ := by rw [Category.assoc]
      _ = smallNerveMap.{u} j ≫ F₀ := by rw [hpt.hom_inv_id, Category.id_comp]
  let Dsub := HigherToposTheory.FiniteLimitColimit.functorSubcategory (smallNerve.{u} SubP) C R
  let Bsub := HigherToposTheory.FiniteLimitColimit.functorSubcategory
    (smallNerve.{u} (Discrete PUnit.{1})) C (fun _ => True)
  let p := HigherToposTheory.FiniteLimitColimit.restrictFunctors
    (E := C) (smallNerveMap.{u} j) (P := R) (Q := fun _ => True) (fun _ _ => trivial)
  have hMmem : functionSpaceVertexEquiv _ C M₀ ∈ Dsub.obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero _ _).mpr (by
      change R ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C M₀))
      rw [Equiv.symm_apply_apply]
      exact isPointwiseRightKan_of_final_tail M₀ hM)
  have hFmem : functionSpaceVertexEquiv _ C F₀ ∈ Dsub.obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero _ _).mpr (by
      change R ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C F₀))
      rw [Equiv.symm_apply_apply]
      exact isPointwiseRightKan_of_final_tail F₀ hF)
  let vM : (Dsub : SSet.{u}) _⦋0⦌ := ⟨_, hMmem⟩
  let vF : (Dsub : SSet.{u}) _⦋0⦌ := ⟨_, hFmem⟩
  have hpv : p.app (op ⦋0⦌) vM = p.app (op ⦋0⦌) vF := by
    apply Subtype.ext
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (HigherToposTheory.FiniteLimitColimit.restrictFunctors_ι
        (E := C) (smallNerveMap.{u} j) (P := R) (Q := fun _ => True) (fun _ _ => trivial)) (op ⦋0⦌)) vM
    have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (HigherToposTheory.FiniteLimitColimit.restrictFunctors_ι
        (E := C) (smallNerveMap.{u} j) (P := R) (Q := fun _ => True) (fun _ _ => trivial)) (op ⦋0⦌)) vF
    change (p.app (op ⦋0⦌) vM).val = ((pre (smallNerveMap.{u} j)).app C).app (op ⦋0⦌) vM.val at h1
    change (p.app (op ⦋0⦌) vF).val = ((pre (smallNerveMap.{u} j)).app C).app (op ⦋0⦌) vF.val at h2
    rw [h1, h2]
    change ((pre (smallNerveMap.{u} j)).app C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C M₀) =
      ((pre (smallNerveMap.{u} j)).app C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C F₀)
    rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre, hres]
  -- Lift `∂Δ[1] ↪ Δ[1]` against the trivial Kan fibration `p`.
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    rwa [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  let bdy : (SSet.boundary 1 : (Δ[1] : SSet.{u}).Subcomplex).toSSet ⟶ (Dsub : SSet.{u}) :=
    LeanFormalizations.Quasicategories.boundaryOneOfVertices
      (SSet.yonedaEquiv (SSet.const vM : (Δ[0] : SSet.{u}) ⟶ _))
      (SSet.yonedaEquiv (SSet.const vF : (Δ[0] : SSet.{u}) ⟶ _))
  have hbdy := LeanFormalizations.Quasicategories.boundaryOneOfVertices_face
    (SSet.const vM : (Δ[0] : SSet.{u}) ⟶ _) (SSet.const vF : (Δ[0] : SSet.{u}) ⟶ _)
  have hsq : CommSq bdy (SSet.boundary 1 : (Δ[1] : SSet.{u}).Subcomplex).ι p
      (SSet.const (p.app (op ⦋0⦌) vM)) := by
    constructor
    apply SSet.boundary.hom_ext
    intro i
    rw [← Category.assoc, hbdy, ← Category.assoc, SSet.boundary.ι_ι]
    fin_cases i
    · change SSet.const vF ≫ p = _
      rw [SSet.const_comp, ← hpv, SSet.comp_const]
    · change SSet.const vM ≫ p = _
      rw [SSet.const_comp, SSet.comp_const]
  have : Mono (SSet.boundary 1 : (Δ[1] : SSet.{u}).Subcomplex).ι := inferInstance
  obtain ⟨liftMap, hleft, hright⟩ :=
    ((hrlp (SSet.boundary 1 : (Δ[1] : SSet.{u}).Subcomplex).ι this).sq_hasLift hsq).exists_lift
  let e : (Δ[1] : SSet.{u}) ⟶ (ihom (smallNerve.{u} SubP)).obj C := liftMap ≫ Dsub.ι
  have he0 : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = functionSpaceVertexEquiv _ C M₀ := by
    have h1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (functionSpaceVertexEquiv _ C M₀) := by
      dsimp only [e]
      rw [← SSet.boundary.ι_ι, Category.assoc,
        ← Category.assoc (SSet.boundary 1 : (Δ[1] : SSet.{u}).Subcomplex).ι, hleft,
        ← Category.assoc, hbdy]
      exact SSet.const_comp _ _
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h2
    exact h2
  have he1 : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = functionSpaceVertexEquiv _ C F₀ := by
    have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (functionSpaceVertexEquiv _ C F₀) := by
      dsimp only [e]
      rw [← SSet.boundary.ι_ι, Category.assoc,
        ← Category.assoc (SSet.boundary 1 : (Δ[1] : SSet.{u}).Subcomplex).ι, hleft,
        ← Category.assoc, hbdy]
      exact SSet.const_comp _ _
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h2
    exact h2
  have hcomp_const : lift (SSet.const (nerveVertex (AsSmall.up.obj (⊥ : SubP)))) (𝟙 Δ[1]) ≫ uncurry e =
      SSet.const (M₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP)))) := by
    have hp_eq : e ≫ (pre (smallNerveMap.{u} j)).app C =
        SSet.const (functionSpaceVertexEquiv _ C (smallNerveMap.{u} j ≫ M₀)) := by
      have h1 := congrArg (· ≫ Bsub.ι) hright
      rw [Category.assoc, HigherToposTheory.FiniteLimitColimit.restrictFunctors_ι,
        ← Category.assoc, SSet.const_comp] at h1
      refine h1.trans (congrArg SSet.const ?_)
      have h2 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (HigherToposTheory.FiniteLimitColimit.restrictFunctors_ι
          (E := C) (smallNerveMap.{u} j) (P := R) (Q := fun _ => True) (fun _ _ => trivial))
          (op ⦋0⦌)) vM
      have hvm : vM.val = functionSpaceVertexEquiv (smallNerve.{u} SubP) C M₀ := rfl
      change (p.app (op ⦋0⦌) vM).val = ((pre (smallNerveMap.{u} j)).app C).app (op ⦋0⦌) vM.val at h2
      rw [hvm] at h2
      exact h2.trans (functionSpaceVertexEquiv_pre _ _)
    exact comp_evalAtVertex_of_pre_const (smallNerveMap.{u} j)
      (nerveVertex (AsSmall.up.obj ⟨PUnit.unit⟩)) (nerveVertex (AsSmall.up.obj (⊥ : SubP)))
      (ComposableArrows.ext₀ rfl) M₀ e hp_eq
  let H : SSet.Homotopy M₀ F₀ :=
    { h := uncurry e
      h₀ := (functionSpaceVertexEquiv _ C).injective (by
        have hι : SSet.ι₀ = lift (𝟙 (smallNerve.{u} SubP)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
        change functionSpaceVertexEquiv _ C (SSet.ι₀ ≫ uncurry e) = functionSpaceVertexEquiv _ C M₀
        rw [hι, ← HigherToposTheory.PresheafToposCotensors.curry_app_vertex, curry_uncurry]
        exact he0)
      h₁ := (functionSpaceVertexEquiv _ C).injective (by
        have hι : SSet.ι₁ = lift (𝟙 (smallNerve.{u} SubP)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
        change functionSpaceVertexEquiv _ C (SSet.ι₁ ≫ uncurry e) = functionSpaceVertexEquiv _ C F₀
        rw [hι, ← HigherToposTheory.PresheafToposCotensors.curry_app_vertex, curry_uncurry]
        exact he1)
      rel := ((Subcomplex.isInitialBot (X := smallNerve.{u} SubP)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  have hbot_comp : natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) =
      eqToHom (congrArg mk hbot) := by
    rw [natTransComponent_natTransHom]
    have hrep : Represents (lift (SSet.const (nerveVertex (AsSmall.up.obj (⊥ : SubP)))) (𝟙 Δ[1]) ≫ H.h)
        (eqToHom (congrArg mk hbot)) := by
      change Represents (lift _ _ ≫ uncurry e) _
      rw [hcomp_const]
      exact represents_const_eqToHom rfl hbot.symm
    exact (hrep.unique ⟨homEdge H _, SliceClassification.homEdge_yoneda H _, rfl⟩).symm
  refine ⟨H, hbot_comp, ?_⟩
  rw [isIso_iff_isIso_natTransComponent]
  intro v
  obtain ⟨y, rfl⟩ := nerveVertex_surjective v
  obtain ⟨x, rfl⟩ : ∃ x : SubP, AsSmall.up.obj x = y := ⟨AsSmall.down.obj y, rfl⟩
  by_cases hx : x = ⊥
  · subst hx
    rw [hbot_comp]
    infer_instance
  · obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr (hM x hx)).isTerminal_homotopyCategory
    obtain ⟨t₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr (hF x hx)).isTerminal_homotopyCategory
    have heq : natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj x)) =
        (t₁.uniqueUpToIso t₂).hom := t₂.hom_ext _ _
    rw [heq]
    infer_instance

/-- Reference cone on `WithTop SubP` pulled back from `WithTop RotP` along `i₀` and `i₁`,
together with an equivalence `γ : c₀ ⟶ rotTop ≫ c₀` that is the identity at `⊥` and `⊤`. -/
private theorem nerveNatTransHomotopy_sub_const {C : SSet.{u}}
    (F_N : smallNerve.{u} RotP ⟶ C)
    (c_N' : smallNerve.{u} (WithTop RotP) ⟶ C)
    (hc_N'_base : smallNerveMap.{u} incRotTop.monotone.functor ≫ c_N' = F_N)
    (arrowXz : (Δ[1] : SSet.{u}) ⟶ C)
    (hF_N_eq : F_N = smallNerveMap.{u} piMap.monotone.functor ≫ fin2Iso.{u}.hom ≫ arrowXz)
    (fTop : WithTop SubP →o WithTop RotP) (fMap : SubP →o RotP)
    (hfTop : ∀ a : SubP, fTop (a : WithTop SubP) = (fMap a : WithTop RotP))
    (hpi : piMap.comp fMap = piSubMap)
    (α : smallFunctor.{u} mTop.monotone.functor ⟶ smallFunctor.{u} fTop.monotone.functor) :
    smallNerveMap.{u} incSubTop.monotone.functor ▷ Δ[1] ≫
      (homotopyPostcomp c_N' (nerveNatTransHomotopy α)).h =
      fst _ _ ≫ smallNerveMap.{u} i₀Map.monotone.functor ≫ F_N := by
  let α' : smallFunctor.{u} mMap.monotone.functor ⟶ smallFunctor.{u} fMap.monotone.functor :=
    { app x := AsSmall.up.map (homOfLE (WithTop.coe_le_coe.mp (by
        have hle : mTop ((AsSmall.down.obj x : SubP) : WithTop SubP) ≤
            fTop ((AsSmall.down.obj x : SubP) : WithTop SubP) :=
          leOfHom (α.app (AsSmall.up.obj ((AsSmall.down.obj x : SubP) : WithTop SubP))).down
        rw [hfTop] at hle
        exact hle)))
      naturality _ _ _ := Subsingleton.elim _ _ }
  have h0_eq (a : SubP) :
      (SSet.const (X := (Δ[0] : SSet.{u}))
        (show (smallNerve.{u} SubP ⊗ Δ[1]) _⦋0⦌ from
          (nerveVertex (AsSmall.up.obj a), stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) =
      (SSet.const (nerveVertex (AsSmall.up.obj a)) : (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} SubP) ≫ SSet.ι₀ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  have h1_eq (a : SubP) :
      (SSet.const (X := (Δ[0] : SSet.{u}))
        (show (smallNerve.{u} SubP ⊗ Δ[1]) _⦋0⦌ from
          (nerveVertex (AsSmall.up.obj a), stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) =
      (SSet.const (nerveVertex (AsSmall.up.obj a)) : (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} SubP) ≫ SSet.ι₁ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  have hcyl : smallNerveMap incSubTop.monotone.functor ▷ Δ[1] ≫ (nerveNatTransHomotopy α).h =
      (nerveNatTransHomotopy α').h ≫ smallNerveMap incRotTop.monotone.functor := by
    apply smallNerve_hom_ext
    intro ⟨v, t⟩
    obtain ⟨⟨a⟩, rfl⟩ := nerveVertex_surjective v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rw [nerveNatTransHomotopy_h, nerveNatTransHomotopy_h]
    fin_cases i
    · change (SSet.const (X := (Δ[0] : SSet.{u}))
          (show (smallNerve.{u} SubP ⊗ Δ[1]) _⦋0⦌ from
            (nerveVertex (AsSmall.up.obj a), stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
          smallNerveMap incSubTop.monotone.functor ▷ Δ[1] ≫ nerveNatTransCylinder α).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (SSet.const (X := (Δ[0] : SSet.{u}))
          (show (smallNerve.{u} SubP ⊗ Δ[1]) _⦋0⦌ from
            (nerveVertex (AsSmall.up.obj a), stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
          nerveNatTransCylinder α' ≫ smallNerveMap incRotTop.monotone.functor).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      have hι : SSet.ι₀ ≫ smallNerveMap incSubTop.monotone.functor ▷ Δ[1] =
          smallNerveMap incSubTop.monotone.functor ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
      rw [h0_eq a, Category.assoc, Category.assoc, reassoc_of% hι, ι₀_nerveNatTransCylinder,
        reassoc_of% ι₀_nerveNatTransCylinder]
      exact ComposableArrows.ext₀ rfl
    · change (SSet.const (X := (Δ[0] : SSet.{u}))
          (show (smallNerve.{u} SubP ⊗ Δ[1]) _⦋0⦌ from
            (nerveVertex (AsSmall.up.obj a), stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
          smallNerveMap incSubTop.monotone.functor ▷ Δ[1] ≫ nerveNatTransCylinder α).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (SSet.const (X := (Δ[0] : SSet.{u}))
          (show (smallNerve.{u} SubP ⊗ Δ[1]) _⦋0⦌ from
            (nerveVertex (AsSmall.up.obj a), stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
          nerveNatTransCylinder α' ≫ smallNerveMap incRotTop.monotone.functor).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      have hι : SSet.ι₁ ≫ smallNerveMap incSubTop.monotone.functor ▷ Δ[1] =
          smallNerveMap incSubTop.monotone.functor ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
      rw [h1_eq a, Category.assoc, Category.assoc, reassoc_of% hι, ι₁_nerveNatTransCylinder,
        reassoc_of% ι₁_nerveNatTransCylinder]
      exact ComposableArrows.ext₀ (congrArg AsSmall.up.obj (hfTop a))
  have hpi_cyl : (nerveNatTransHomotopy α').h ≫ smallNerveMap piMap.monotone.functor =
      fst _ _ ≫ smallNerveMap piSubMap.monotone.functor := by
    apply smallNerve_hom_ext
    intro ⟨v, t⟩
    obtain ⟨⟨a⟩, rfl⟩ := nerveVertex_surjective v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rw [nerveNatTransHomotopy_h]
    fin_cases i
    · change (SSet.const (X := (Δ[0] : SSet.{u}))
          (show (smallNerve.{u} SubP ⊗ Δ[1]) _⦋0⦌ from
            (nerveVertex (AsSmall.up.obj a), stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
          nerveNatTransCylinder α' ≫ smallNerveMap piMap.monotone.functor).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [h0_eq a, Category.assoc, reassoc_of% ι₀_nerveNatTransCylinder]
      exact ComposableArrows.ext₀ (congrArg AsSmall.up.obj
        (congrArg (fun g : SubP →o Fin 2 => g a) piMap_comp_m))
    · change (SSet.const (X := (Δ[0] : SSet.{u}))
          (show (smallNerve.{u} SubP ⊗ Δ[1]) _⦋0⦌ from
            (nerveVertex (AsSmall.up.obj a), stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
          nerveNatTransCylinder α' ≫ smallNerveMap piMap.monotone.functor).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [h1_eq a, Category.assoc, reassoc_of% ι₁_nerveNatTransCylinder]
      exact ComposableArrows.ext₀ (congrArg AsSmall.up.obj
        (congrArg (fun g : SubP →o Fin 2 => g a) hpi))
  change smallNerveMap incSubTop.monotone.functor ▷ Δ[1] ≫ (nerveNatTransHomotopy α).h ≫ c_N' = _
  rw [← Category.assoc, hcyl, Category.assoc, hc_N'_base, hF_N_eq,
    ← Category.assoc (nerveNatTransHomotopy α').h, hpi_cyl, Category.assoc]
  rfl

private theorem exists_pi_cone_rot_id {C : SSet.{u}} [C.Quasicategory]
    (hc : AdmitsFiniteColimits C) (arrowXz : (Δ[1] : SSet.{u}) ⟶ C) :
    let F_N : smallNerve.{u} RotP ⟶ C := smallNerveMap piMap.monotone.functor ≫ fin2Iso.hom ≫ arrowXz
    let F₀ : smallNerve.{u} SubP ⟶ C := smallNerveMap i₀Map.monotone.functor ≫ F_N
    ∃ (c₀ : smallNerve.{u} (WithTop SubP) ⟶ C)
      (γ : functorHomotopyObj c₀ ⟶ functorHomotopyObj (smallNerveMap (orderIsoToHom rotTop).monotone.functor ≫ c₀))
      (hc0_c1_top : c₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
        (smallNerveMap (orderIsoToHom rotTop).monotone.functor ≫ c₀).app (op ⦋0⦌)
          (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))))
      (hc0_bot_val : c₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
        F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))))
      (hc1_bot_val : (smallNerveMap (orderIsoToHom rotTop).monotone.functor ≫ c₀).app (op ⦋0⦌)
        (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
        F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP)))),
      smallNerveMap incSubTop.monotone.functor ≫ c₀ = F₀ ∧
      IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop SubP))) c₀ ∧
      natTransComponent γ (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
        eqToHom (congrArg mk hc0_c1_top) ∧
      natTransComponent γ (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
        eqToHom (congrArg mk (hc0_bot_val.trans hc1_bot_val.symm)) := by
  intro F_N F₀
  have hF₁ : smallNerveMap i₁Map.monotone.functor ≫ F_N = F₀ := by
    dsimp only [F_N, F₀]
    have h1 : smallNerveMap.{u} i₁Map.monotone.functor ≫ smallNerveMap piMap.monotone.functor =
        smallNerveMap.{u} piSubMap.monotone.functor := by
      rw [← piMap_comp_i₁]; rfl
    have h2 : smallNerveMap.{u} i₀Map.monotone.functor ≫ smallNerveMap piMap.monotone.functor =
        smallNerveMap.{u} piSubMap.monotone.functor := rfl
    rw [← Category.assoc, ← Category.assoc, h1, ← h2, Category.assoc, Category.assoc]
  have hFm : smallNerveMap mMap.monotone.functor ≫ F_N = F₀ := by
    dsimp only [F_N, F₀]
    have h1 : smallNerveMap.{u} mMap.monotone.functor ≫ smallNerveMap piMap.monotone.functor =
        smallNerveMap.{u} piSubMap.monotone.functor := by
      rw [← piMap_comp_m]; rfl
    have h2 : smallNerveMap.{u} i₀Map.monotone.functor ≫ smallNerveMap piMap.monotone.functor =
        smallNerveMap.{u} piSubMap.monotone.functor := rfl
    rw [← Category.assoc, ← Category.assoc, h1, ← h2, Category.assoc, Category.assoc]
  -- Step 3: Take a colimit cone of `F_N` on `WithTop RotP`.
  have : Finite RotPoset0 :=
    Finite.of_surjective (fun x : Fin 3 × Fin 4 =>
      match x.1 with
      | 0 => .bot x.2
      | 1 => .mid x.2
      | 2 => .top x.2) (fun r => by
        cases r with
        | bot k => exact ⟨(0, k), rfl⟩
        | mid k => exact ⟨(1, k), rfl⟩
        | top k => exact ⟨(2, k), rfl⟩)
  have : Finite RotP := inferInstanceAs (Finite (Option RotPoset0))
  have : Finite (ULift.{u} RotP) := Finite.of_equiv RotP Equiv.ulift.symm
  have hFinUlift : (nerve (ULift.{u} RotP)).Finite :=
    { finite := Finite.of_injective
        (fun x : (nerve (ULift.{u} RotP)).N => (Set.range x.simplex.obj : Set (ULift.{u} RotP)))
        (fun x y h => le_antisymm
          ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff x.simplex y.simplex).2 (le_of_eq h))
          ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff y.simplex x.simplex).2 (le_of_eq h.symm))) }
  obtain ⟨c_N0, hc_N0_base, hc_N0_colim⟩ :=
    hc (nerve (ULift.{u} RotP)) ((nerveUliftIsoSmall.{u} RotP).hom ≫ F_N)
  let c_N : simplicialJoin (smallNerve.{u} RotP) (Δ[0] : SSet.{u}) ⟶ C :=
    simplicialRightConeFunctor.map (nerveUliftIsoSmall.{u} RotP).inv ≫ c_N0
  have hc_N_base : simplicialJoinInl _ _ ≫ c_N = F_N := by
    change simplicialJoinInl _ _ ≫
      simplicialJoinBifunctor.map ((nerveUliftIsoSmall.{u} RotP).inv ×ₘ 𝟙 Δ[0]) ≫ c_N0 = F_N
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hc_N0_base,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hc_N_colim : IsColimitDiagram c_N :=
    ((isCofinal_of_isIso (nerveUliftIsoSmall.{u} RotP).inv).isColimitDiagram_reindex_iff c_N0).mpr
      hc_N0_colim
  -- Identify `simplicialJoin (smallNerve P) Δ[0]` with `smallNerve (WithTop P)` for `RotP` and `SubP`.
  have : (smallFunctor.{u} incRotTop.monotone.functor).Full :=
    ⟨fun f => ⟨AsSmall.up.map (homOfLE (WithTop.coe_le_coe.mp (leOfHom f.down))),
      Subsingleton.elim _ _⟩⟩
  have : (smallFunctor.{u} incRotTop.monotone.functor).Faithful :=
    ⟨fun _ => Subsingleton.elim _ _⟩
  obtain ⟨eRot, heRot_inl, heRot_inr⟩ := exists_rightConeIso_nerve
    (smallFunctor.{u} incRotTop.monotone.functor)
    (fun a b h => ULift.ext (WithTop.coe_injective (congrArg ULift.down h)))
    (AsSmall.up.obj (⊤ : WithTop RotP))
    (fun d => by
      rcases d with ⟨d⟩
      cases d with
      | top => exact ⟨fun h => (h rfl).elim, fun ⟨a, ha⟩ => by cases congrArg ULift.down ha⟩
      | coe r => exact ⟨fun _ => ⟨AsSmall.up.obj r, rfl⟩, fun _ h => by cases h⟩)
    (fun d => ⟨{ default := AsSmall.up.map (homOfLE le_top)
                 uniq _ := Subsingleton.elim _ _ }⟩)
    (fun d f => ULift.ext (top_le_iff.mp (leOfHom f.down)))
  have : (smallFunctor.{u} incSubTop.monotone.functor).Full :=
    ⟨fun f => ⟨AsSmall.up.map (homOfLE (WithTop.coe_le_coe.mp (leOfHom f.down))),
      Subsingleton.elim _ _⟩⟩
  have : (smallFunctor.{u} incSubTop.monotone.functor).Faithful :=
    ⟨fun _ => Subsingleton.elim _ _⟩
  obtain ⟨eSub, heSub_inl, heSub_inr⟩ := exists_rightConeIso_nerve
    (smallFunctor.{u} incSubTop.monotone.functor)
    (fun a b h => ULift.ext (WithTop.coe_injective (congrArg ULift.down h)))
    (AsSmall.up.obj (⊤ : WithTop SubP))
    (fun d => by
      rcases d with ⟨d⟩
      cases d with
      | top => exact ⟨fun h => (h rfl).elim, fun ⟨a, ha⟩ => by cases congrArg ULift.down ha⟩
      | coe r => exact ⟨fun _ => ⟨AsSmall.up.obj r, rfl⟩, fun _ h => by cases h⟩)
    (fun d => ⟨{ default := AsSmall.up.map (homOfLE le_top)
                 uniq _ := Subsingleton.elim _ _ }⟩)
    (fun d f => ULift.ext (top_le_iff.mp (leOfHom f.down)))
  have hConeComm : eSub.inv ≫
      simplicialRightConeFunctor.map (smallNerveMap.{u} i₀Map.monotone.functor) ≫ eRot.hom =
      smallNerveMap.{u} i₀Top.monotone.functor := by
    apply smallNerve_hom_ext
    intro v
    obtain ⟨y, rfl⟩ := nerveVertex_surjective v
    obtain ⟨x, rfl⟩ : ∃ x : WithTop SubP, AsSmall.up.obj x = y := ⟨AsSmall.down.obj y, rfl⟩
    cases x with
    | top =>
      have hv : nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)) =
          (simplicialJoinInr _ _ ≫ eSub.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
        rw [heSub_inr]; rfl
      conv_lhs => rw [hv]
      change ((simplicialJoinInr _ _ ≫ eSub.hom) ≫ eSub.inv ≫
        simplicialRightConeFunctor.map (smallNerveMap.{u} i₀Map.monotone.functor) ≫ eRot.hom).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      change ((simplicialJoinInr _ _ ≫
        simplicialJoinBifunctor.map (smallNerveMap.{u} i₀Map.monotone.functor ×ₘ 𝟙 Δ[0])) ≫
        eRot.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [simplicialJoinInr_naturality, Category.assoc, heRot_inr, Category.id_comp]
      exact ComposableArrows.ext₀ rfl
    | coe a =>
      have hv : nerveVertex (AsSmall.up.obj ((a : SubP) : WithTop SubP)) =
          (simplicialJoinInl _ _ ≫ eSub.hom).app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a)) := by
        rw [heSub_inl]; exact ComposableArrows.ext₀ rfl
      conv_lhs => rw [hv]
      change ((simplicialJoinInl _ _ ≫ eSub.hom) ≫ eSub.inv ≫
        simplicialRightConeFunctor.map (smallNerveMap.{u} i₀Map.monotone.functor) ≫ eRot.hom).app
          (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a)) = _
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      change ((simplicialJoinInl _ _ ≫
        simplicialJoinBifunctor.map (smallNerveMap.{u} i₀Map.monotone.functor ×ₘ 𝟙 Δ[0])) ≫
        eRot.hom).app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a)) = _
      rw [simplicialJoinInl_naturality, Category.assoc, heRot_inl]
      exact ComposableArrows.ext₀ rfl
  let c_N' : smallNerve.{u} (WithTop RotP) ⟶ C := eRot.inv ≫ c_N
  let c₀ : smallNerve.{u} (WithTop SubP) ⟶ C := smallNerveMap i₀Top.monotone.functor ≫ c_N'
  let c₁ : smallNerve.{u} (WithTop SubP) ⟶ C := smallNerveMap i₁Top.monotone.functor ≫ c_N'
  let c_m : smallNerve.{u} (WithTop SubP) ⟶ C := smallNerveMap mTop.monotone.functor ≫ c_N'
  have hc_N'_base : smallNerveMap incRotTop.monotone.functor ≫ c_N' = F_N := by
    calc smallNerveMap incRotTop.monotone.functor ≫ c_N'
        = (simplicialJoinInl (nerve (AsSmall.{u} RotP)) Δ[0] ≫ eRot.hom) ≫ eRot.inv ≫ c_N := by
            rw [heRot_inl]
      _ = simplicialJoinInl (nerve (AsSmall.{u} RotP)) Δ[0] ≫ (eRot.hom ≫ eRot.inv) ≫ c_N := by
            simp only [Category.assoc]
      _ = F_N := by rw [eRot.hom_inv_id, Category.id_comp]; exact hc_N_base
  have hc₀_base : smallNerveMap incSubTop.monotone.functor ≫ c₀ = F₀ := by
    have hcomp : smallNerveMap.{u} incSubTop.monotone.functor ≫
        smallNerveMap i₀Top.monotone.functor =
        smallNerveMap.{u} i₀Map.monotone.functor ≫ smallNerveMap incRotTop.monotone.functor := rfl
    change (smallNerveMap incSubTop.monotone.functor ≫ smallNerveMap i₀Top.monotone.functor) ≫
      c_N' = F₀
    rw [hcomp, Category.assoc, hc_N'_base]
  have hc₁_eq : c₁ = smallNerveMap (orderIsoToHom rotTop).monotone.functor ≫ c₀ := rfl
  have hKan_c₀ : IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop SubP))) c₀ := by
    rw [isPointwiseLeftKan_iff_isLeftKanAt_of_not]
    intro d hd
    obtain rfl : d = ⊤ := not_not.mp hd
    let L : AsSmall.{u} SubP ⥤ CostructuredArrow (smallFunctor.{u} incSubTop.monotone.functor)
        (AsSmall.up.obj (⊤ : WithTop SubP)) :=
      { obj a := CostructuredArrow.mk (AsSmall.up.map (homOfLE (le_top : ((AsSmall.down.obj a : SubP) : WithTop SubP) ≤ ⊤)))
        map f := CostructuredArrow.homMk f (Subsingleton.elim _ _)
        map_id _ := CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
        map_comp _ _ := CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _) }
    have hL : HasInitialFactorizations (smallProperty (· ≠ (⊤ : WithTop SubP))) L := by
      intro x hx f
      rcases x with ⟨x⟩
      cases x with
      | top => exact (hx rfl).elim
      | coe a =>
        refine ⟨AsSmall.up.obj a, 𝟙 _, Category.id_comp _, fun t' g' _ =>
          ⟨AsSmall.up.map (homOfLE (WithTop.coe_le_coe.mp (leOfHom g'.down))),
            ULift.ext (Subsingleton.elim _ _), fun _ _ => ULift.ext (Subsingleton.elim _ _)⟩⟩
    have hcone_eq : costructuredCone L = eSub.hom := by
      apply smallNerve_hom_ext
      intro v
      obtain ⟨y, hx⟩ := nerveVertex_surjective (eSub.hom.app (op ⦋0⦌) v)
      obtain ⟨x, rfl⟩ : ∃ x : WithTop SubP, AsSmall.up.obj x = y := ⟨AsSmall.down.obj y, rfl⟩
      have hv : v = eSub.inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj x)) := by
        rw [hx]
        change v = (eSub.hom ≫ eSub.inv).app (op ⦋0⦌) v
        rw [eSub.hom_inv_id]; rfl
      rw [hv]
      cases x with
      | top =>
        have hv' : nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)) =
            (simplicialJoinInr _ _ ≫ eSub.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
          rw [heSub_inr]; rfl
        rw [hv']
        change ((simplicialJoinInr _ _ ≫ eSub.hom) ≫ eSub.inv ≫ costructuredCone L).app
            (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          ((simplicialJoinInr _ _ ≫ eSub.hom) ≫ eSub.inv ≫ eSub.hom).app
            (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
        rw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id_assoc,
          inr_costructuredCone, heSub_inr]
      | coe a =>
        have hv' : nerveVertex (AsSmall.up.obj ((a : SubP) : WithTop SubP)) =
            (simplicialJoinInl _ _ ≫ eSub.hom).app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a)) := by
          rw [heSub_inl]; exact ComposableArrows.ext₀ rfl
        rw [hv']
        change ((simplicialJoinInl _ _ ≫ eSub.hom) ≫ eSub.inv ≫ costructuredCone L).app
            (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a)) =
          ((simplicialJoinInl _ _ ≫ eSub.hom) ≫ eSub.inv ≫ eSub.hom).app
            (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a))
        rw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id_assoc,
          inl_costructuredCone, heSub_inl]
        rfl
    rw [IsLeftKanAt, isColimitDiagram_inducedCommaCone_iff (hj := fun _ h => by cases h) hL,
      hcone_eq]
    have hreidx : eSub.hom ≫ c₀ =
        simplicialRightConeFunctor.map (smallNerveMap.{u} i₀Map.monotone.functor) ≫ c_N := by
      dsimp only [c₀, c_N']
      rw [← hConeComm]
      erw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id_assoc]
      rfl
    rw [hreidx]
    exact (isCofinal_i₀.isColimitDiagram_reindex_iff c_N).mpr hc_N_colim
  -- Step 5: Construct the homotopy `γ : c₀ ≅ c₁` with identity component at every vertex.
  let α₀ : smallFunctor.{u} mTop.monotone.functor ⟶ smallFunctor.{u} i₀Top.monotone.functor :=
    { app x := AsSmall.up.map (homOfLE (mTop_le_i₀Top (ULift.down x)))
      naturality _ _ _ := Subsingleton.elim _ _ }
  let α₁ : smallFunctor.{u} mTop.monotone.functor ⟶ smallFunctor.{u} i₁Top.monotone.functor :=
    { app x := AsSmall.up.map (homOfLE (mTop_le_i₁Top (ULift.down x)))
      naturality _ _ _ := Subsingleton.elim _ _ }
  let H₀ : SSet.Homotopy c_m c₀ := homotopyPostcomp c_N' (nerveNatTransHomotopy α₀)
  let H₁ : SSet.Homotopy c_m c₁ := homotopyPostcomp c_N' (nerveNatTransHomotopy α₁)
  have hc0_top_eq : c₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
      c_m.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) :=
    congrArg (c_N'.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hc1_top_eq : c₁.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
      c_m.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) :=
    congrArg (c_N'.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hc0_c1_top : c₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
      c₁.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) :=
    hc0_top_eq.trans hc1_top_eq.symm
  have hH₀_top : natTransComponent (natTransHom H₀) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
      eqToHom (congrArg mk hc0_top_eq.symm) := by
    rw [natTransComponent_natTransHom]
    have hconst : lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) ≫
        (nerveNatTransHomotopy α₀).h = SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop RotP))) := by
      apply smallNerve_hom_ext
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i
      · have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
            lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) ≫
            (nerveNatTransHomotopy α₀).h =
            (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) :
              (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} (WithTop SubP)) ≫
            smallNerveMap mTop.monotone.functor := by
          have : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) =
              (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) :
                (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} (WithTop SubP)) ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
          rw [← Category.assoc, this, Category.assoc, nerveNatTransHomotopy_h, ι₀_nerveNatTransCylinder]
        have h0' := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ _ => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h0
        simpa [SSet.const_comp] using h0'.trans
          (ComposableArrows.ext₀ rfl :
            (smallNerveMap mTop.monotone.functor).app (op ⦋0⦌)
              (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
            nerveVertex (AsSmall.up.obj (⊤ : WithTop RotP)))
      · have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
            lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) ≫
            (nerveNatTransHomotopy α₀).h =
            (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) :
              (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} (WithTop SubP)) ≫
            smallNerveMap i₀Top.monotone.functor := by
          have : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) =
              (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) :
                (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} (WithTop SubP)) ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
          rw [← Category.assoc, this, Category.assoc, nerveNatTransHomotopy_h, ι₁_nerveNatTransCylinder]
        have h1' := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ _ => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
        simpa [SSet.const_comp] using h1'.trans
          (ComposableArrows.ext₀ rfl :
            (smallNerveMap i₀Top.monotone.functor).app (op ⦋0⦌)
              (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
            nerveVertex (AsSmall.up.obj (⊤ : WithTop RotP)))
    have hcomp : lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) ≫
        H₀.h = SSet.const (c_m.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) := by
      change (lift _ (𝟙 Δ[1]) ≫ (nerveNatTransHomotopy α₀).h) ≫ c_N' = _
      rw [hconst, SSet.const_comp]
      rfl
    have hrep : Represents (lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) ≫ H₀.h)
        (eqToHom (congrArg mk hc0_top_eq.symm)) := by
      rw [hcomp]
      exact represents_const_eqToHom rfl hc0_top_eq
    exact (hrep.unique ⟨homEdge H₀ _, SliceClassification.homEdge_yoneda H₀ _, rfl⟩).symm
  have hH₁_top : natTransComponent (natTransHom H₁) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
      eqToHom (congrArg mk hc1_top_eq.symm) := by
    rw [natTransComponent_natTransHom]
    have hconst : lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) ≫
        (nerveNatTransHomotopy α₁).h = SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop RotP))) := by
      apply smallNerve_hom_ext
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i
      · have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
            lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) ≫
            (nerveNatTransHomotopy α₁).h =
            (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) :
              (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} (WithTop SubP)) ≫
            smallNerveMap mTop.monotone.functor := by
          have : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) =
              (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) :
                (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} (WithTop SubP)) ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
          rw [← Category.assoc, this, Category.assoc, nerveNatTransHomotopy_h, ι₀_nerveNatTransCylinder]
        have h0' := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ _ => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h0
        simpa [SSet.const_comp] using h0'.trans
          (ComposableArrows.ext₀ rfl :
            (smallNerveMap mTop.monotone.functor).app (op ⦋0⦌)
              (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
            nerveVertex (AsSmall.up.obj (⊤ : WithTop RotP)))
      · have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
            lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) ≫
            (nerveNatTransHomotopy α₁).h =
            (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) :
              (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} (WithTop SubP)) ≫
            smallNerveMap i₁Top.monotone.functor := by
          have : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) =
              (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) :
                (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} (WithTop SubP)) ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
          rw [← Category.assoc, this, Category.assoc, nerveNatTransHomotopy_h, ι₁_nerveNatTransCylinder]
        have h1' := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ _ => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
        simpa [SSet.const_comp] using h1'.trans
          (ComposableArrows.ext₀ rfl :
            (smallNerveMap i₁Top.monotone.functor).app (op ⦋0⦌)
              (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
            nerveVertex (AsSmall.up.obj (⊤ : WithTop RotP)))
    have hcomp : lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) ≫
        H₁.h = SSet.const (c_m.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) := by
      change (lift _ (𝟙 Δ[1]) ≫ (nerveNatTransHomotopy α₁).h) ≫ c_N' = _
      rw [hconst, SSet.const_comp]
      rfl
    have hrep : Represents (lift (SSet.const (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) (𝟙 Δ[1]) ≫ H₁.h)
        (eqToHom (congrArg mk hc1_top_eq.symm)) := by
      rw [hcomp]
      exact represents_const_eqToHom rfl hc1_top_eq
    exact (hrep.unique ⟨homEdge H₁ _, SliceClassification.homEdge_yoneda H₁ _, rfl⟩).symm
  -- On `SubP`, both `H₀` and `H₁` restrict to the constant homotopy at `F₀`.
  have hH₀_sub : smallNerveMap incSubTop.monotone.functor ▷ Δ[1] ≫ H₀.h = fst _ _ ≫ F₀ :=
    nerveNatTransHomotopy_sub_const F_N c_N' hc_N'_base arrowXz rfl i₀Top i₀Map (fun _ => rfl) rfl α₀
  have hH₁_sub : smallNerveMap incSubTop.monotone.functor ▷ Δ[1] ≫ H₁.h = fst _ _ ≫ F₀ :=
    nerveNatTransHomotopy_sub_const F_N c_N' hc_N'_base arrowXz rfl i₁Top i₁Map (fun _ => rfl) piMap_comp_i₁ α₁
  have hH₀_comp_sub (a : SubP) :
      natTransComponent (natTransHom H₀) (nerveVertex (AsSmall.up.obj (a : WithTop SubP))) =
        eqToHom (by
          change mk ((smallNerveMap incSubTop.monotone.functor ≫ c_m).app (op ⦋0⦌)
            (nerveVertex (AsSmall.up.obj a))) =
            mk ((smallNerveMap incSubTop.monotone.functor ≫ c₀).app (op ⦋0⦌)
              (nerveVertex (AsSmall.up.obj a)))
          have h1 : smallNerveMap incSubTop.monotone.functor ≫ c_m = F₀ := by
            change (smallNerveMap mMap.monotone.functor ≫ smallNerveMap incRotTop.monotone.functor) ≫ c_N' = F₀
            rw [Category.assoc, hc_N'_base, hFm]
          rw [h1, hc₀_base]) := by
    rw [natTransComponent_natTransHom]
    have hcomp : lift (SSet.const (nerveVertex (AsSmall.up.obj (a : WithTop SubP)))) (𝟙 Δ[1]) ≫
        H₀.h = SSet.const (F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a))) := by
      have hfac : lift (SSet.const (nerveVertex (AsSmall.up.obj (a : WithTop SubP)))) (𝟙 Δ[1]) =
          lift (SSet.const (nerveVertex (AsSmall.up.obj a))) (𝟙 Δ[1]) ≫
            smallNerveMap incSubTop.monotone.functor ▷ Δ[1] := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.const_comp]; rfl
        · simp
      rw [hfac, Category.assoc, hH₀_sub, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
        SSet.const_comp]
    have hm_val : c_m.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (a : WithTop SubP))) =
        F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a)) := by
      have h1 : smallNerveMap incSubTop.monotone.functor ≫ c_m = F₀ := by
        change (smallNerveMap mMap.monotone.functor ≫ smallNerveMap incRotTop.monotone.functor) ≫ c_N' = F₀
        rw [Category.assoc, hc_N'_base, hFm]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) (nerveVertex (AsSmall.up.obj a))
    have hc0_val : c₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (a : WithTop SubP))) =
        F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a)) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hc₀_base (op ⦋0⦌)) (nerveVertex (AsSmall.up.obj a))
    have hrep : Represents (lift (SSet.const (nerveVertex (AsSmall.up.obj (a : WithTop SubP)))) (𝟙 Δ[1]) ≫ H₀.h)
        (eqToHom (congrArg mk (hm_val.trans hc0_val.symm))) := by
      rw [hcomp]
      exact represents_const_eqToHom hm_val hc0_val
    exact (hrep.unique ⟨homEdge H₀ _, SliceClassification.homEdge_yoneda H₀ _, rfl⟩).symm
  have hH₁_comp_sub (a : SubP) :
      natTransComponent (natTransHom H₁) (nerveVertex (AsSmall.up.obj (a : WithTop SubP))) =
        eqToHom (by
          change mk ((smallNerveMap incSubTop.monotone.functor ≫ c_m).app (op ⦋0⦌)
            (nerveVertex (AsSmall.up.obj a))) =
            mk ((smallNerveMap incSubTop.monotone.functor ≫ c₁).app (op ⦋0⦌)
              (nerveVertex (AsSmall.up.obj a)))
          have h1 : smallNerveMap incSubTop.monotone.functor ≫ c_m = F₀ := by
            change (smallNerveMap mMap.monotone.functor ≫ smallNerveMap incRotTop.monotone.functor) ≫ c_N' = F₀
            rw [Category.assoc, hc_N'_base, hFm]
          have h2 : smallNerveMap incSubTop.monotone.functor ≫ c₁ = F₀ := by
            change (smallNerveMap i₁Map.monotone.functor ≫ smallNerveMap incRotTop.monotone.functor) ≫ c_N' = F₀
            rw [Category.assoc, hc_N'_base, hF₁]
          rw [h1, h2]) := by
    rw [natTransComponent_natTransHom]
    have hcomp : lift (SSet.const (nerveVertex (AsSmall.up.obj (a : WithTop SubP)))) (𝟙 Δ[1]) ≫
        H₁.h = SSet.const (F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a))) := by
      have hfac : lift (SSet.const (nerveVertex (AsSmall.up.obj (a : WithTop SubP)))) (𝟙 Δ[1]) =
          lift (SSet.const (nerveVertex (AsSmall.up.obj a))) (𝟙 Δ[1]) ≫
            smallNerveMap incSubTop.monotone.functor ▷ Δ[1] := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.const_comp]; rfl
        · simp
      rw [hfac, Category.assoc, hH₁_sub, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
        SSet.const_comp]
    have hm_val : c_m.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (a : WithTop SubP))) =
        F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a)) := by
      have h1 : smallNerveMap incSubTop.monotone.functor ≫ c_m = F₀ := by
        change (smallNerveMap mMap.monotone.functor ≫ smallNerveMap incRotTop.monotone.functor) ≫ c_N' = F₀
        rw [Category.assoc, hc_N'_base, hFm]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) (nerveVertex (AsSmall.up.obj a))
    have hc1_val : c₁.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (a : WithTop SubP))) =
        F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a)) := by
      have h2 : smallNerveMap incSubTop.monotone.functor ≫ c₁ = F₀ := by
        change (smallNerveMap i₁Map.monotone.functor ≫ smallNerveMap incRotTop.monotone.functor) ≫ c_N' = F₀
        rw [Category.assoc, hc_N'_base, hF₁]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h2 (op ⦋0⦌)) (nerveVertex (AsSmall.up.obj a))
    have hrep : Represents (lift (SSet.const (nerveVertex (AsSmall.up.obj (a : WithTop SubP)))) (𝟙 Δ[1]) ≫ H₁.h)
        (eqToHom (congrArg mk (hm_val.trans hc1_val.symm))) := by
      rw [hcomp]
      exact represents_const_eqToHom hm_val hc1_val
    exact (hrep.unique ⟨homEdge H₁ _, SliceClassification.homEdge_yoneda H₁ _, rfl⟩).symm
  have : IsIso (natTransHom H₀) := by
    rw [isIso_iff_isIso_natTransComponent]
    intro v
    obtain ⟨y, rfl⟩ := nerveVertex_surjective v
    obtain ⟨x, rfl⟩ : ∃ x : WithTop SubP, AsSmall.up.obj x = y := ⟨AsSmall.down.obj y, rfl⟩
    cases x with
    | top => rw [hH₀_top]; infer_instance
    | coe a => rw [hH₀_comp_sub a]; infer_instance
  let γ : functorHomotopyObj c₀ ⟶ functorHomotopyObj c₁ := inv (natTransHom H₀) ≫ natTransHom H₁
  have hγ_top : natTransComponent γ (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
      eqToHom (congrArg mk hc0_c1_top) := by
    have hinv : natTransComponent (inv (natTransHom H₀))
        (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
        eqToHom (congrArg mk hc0_top_eq) := by
      have h1 := congrArg (natTransComponent · (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))))
        (IsIso.hom_inv_id (natTransHom H₀))
      rw [natTransComponent_comp, natTransComponent_id, hH₀_top] at h1
      have h2 := congrArg (eqToHom (congrArg mk hc0_top_eq) ≫ ·) h1
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Category.comp_id] using h2
    rw [natTransComponent_comp, hinv, hH₁_top, eqToHom_trans]
  have hc_sub_val (fTop : WithTop SubP →o WithTop RotP) (fMap : SubP →o RotP)
      (h : smallNerveMap incSubTop.monotone.functor ≫ (smallNerveMap fTop.monotone.functor ≫ c_N') = F₀) :
      (smallNerveMap fTop.monotone.functor ≫ c_N').app (op ⦋0⦌)
          (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
        F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      (nerveVertex (AsSmall.up.obj (⊥ : SubP)))
    exact (congrArg ((smallNerveMap fTop.monotone.functor ≫ c_N').app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)).trans h1
  have hc0_bot_val : c₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
      F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) :=
    hc_sub_val i₀Top i₀Map hc₀_base
  have hcm_bot_val : c_m.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
      F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) :=
    hc_sub_val mTop mMap (by
      change (smallNerveMap mMap.monotone.functor ≫ smallNerveMap incRotTop.monotone.functor) ≫ c_N' = F₀
      rw [Category.assoc, hc_N'_base, hFm])
  have hc1_bot_val : c₁.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
      F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) :=
    hc_sub_val i₁Top i₁Map (by
      change (smallNerveMap i₁Map.monotone.functor ≫ smallNerveMap incRotTop.monotone.functor) ≫ c_N' = F₀
      rw [Category.assoc, hc_N'_base, hF₁])
  have hγ_bot : natTransComponent γ (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
      eqToHom (congrArg mk (hc0_bot_val.trans hc1_bot_val.symm)) := by
    have h1 := congrArg (natTransComponent · (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))))
      (IsIso.hom_inv_id (natTransHom H₀))
    rw [natTransComponent_comp, natTransComponent_id, hH₀_comp_sub ⊥] at h1
    have hinv : natTransComponent (inv (natTransHom H₀))
        (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
        eqToHom (congrArg mk (hc0_bot_val.trans hcm_bot_val.symm)) := by
      have h2 := congrArg (eqToHom (congrArg mk (hc0_bot_val.trans hcm_bot_val.symm)) ≫ ·) h1
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at h2
      exact h2
    rw [natTransComponent_comp, hinv, hH₁_comp_sub ⊥, eqToHom_trans]
  exact ⟨c₀, γ, hc0_c1_top, hc0_bot_val, hc1_bot_val, hc₀_base, hKan_c₀, hγ_top, hγ_bot⟩

/-- Morphisms out of a pointwise left Kan extension from `SubP` to `WithTop SubP` are uniquely
determined by their restriction to `SubP`. -/
private theorem eq_of_whiskerLeft_incSubTop {C : SSet.{u}} [C.Quasicategory]
    {F' G' : smallNerve.{u} (WithTop SubP) ⟶ C} {F₀' G₀' : smallNerve.{u} SubP ⟶ C}
    (hF' : smallNerveMap.{u} incSubTop.monotone.functor ≫ F' = F₀')
    (hG' : smallNerveMap.{u} incSubTop.monotone.functor ≫ G' = G₀')
    (hKanF' : IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop SubP))) F')
    {u v : functorHomotopyObj F' ⟶ functorHomotopyObj G'}
    (h : natTransWhiskerLeft (smallNerveMap.{u} incSubTop.monotone.functor) hF' hG' u =
      natTransWhiskerLeft (smallNerveMap.{u} incSubTop.monotone.functor) hF' hG' v) :
    u = v := by
  have : incSubTop.monotone.functor.Full :=
    ⟨fun f => ⟨homOfLE (WithTop.coe_le_coe.mp (leOfHom f)), Subsingleton.elim _ _⟩⟩
  have : incSubTop.monotone.functor.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hjSub : IsFullInclusion (smallFunctor.{u} incSubTop.monotone.functor)
      (smallProperty (· ≠ (⊤ : WithTop SubP))) :=
    isFullInclusion_smallFunctor (fun _ _ h => WithTop.coe_injective h)
      (fun d => by
        cases d with
        | top => exact ⟨fun h => (h rfl).elim, fun ⟨_, ha⟩ => by cases ha⟩
        | coe a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ h => by cases h⟩)
  obtain ⟨e, -, he⟩ := hjSub.exists_iso_fullSubcategory
  have hbij := CompactGlobalSectionsMate.bijective_mapHomotopyCategory_pre_of_isPointwiseLeftKan
    (smallProperty (· ≠ (⊤ : WithTop SubP))) F' G' hKanF'
  have hpre : (mapHomotopyCategory ((pre (smallNerveMap.{u} incSubTop.monotone.functor)).app C)).map u =
      (mapHomotopyCategory ((pre (smallNerveMap.{u} incSubTop.monotone.functor)).app C)).map v := by
    obtain ⟨p, q, hwl⟩ := natTransWhiskerLeft_eq (smallNerveMap.{u} incSubTop.monotone.functor) hF' hG'
    rw [hwl] at h
    exact (cancel_mono (eqToHom q)).mp ((cancel_epi (eqToHom p)).mp h)
  apply hbij.1
  have he_pre : (pre (smallNerveMap.{u} incSubTop.monotone.functor)).app C =
      (pre (fullSubcategory _ (smallProperty (· ≠ (⊤ : WithTop SubP)))).ι).app C ≫
        (pre e.hom).app C := by
    rw [← NatTrans.comp_app, ← pre_map, he]
  have : IsIso ((pre e.hom).app C) :=
    ⟨(pre e.inv).app C,
      by rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id]; rfl,
      by rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id]; rfl⟩
  have hff : (mapHomotopyCategory ((pre e.hom).app C)).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences.of_isIso _)).isEquivalence_mapHomotopyCategory
  apply hff.faithful.map_injective
  have hcomp_eq : mapHomotopyCategory ((pre (smallNerveMap.{u} incSubTop.monotone.functor)).app C) =
      mapHomotopyCategory ((pre (fullSubcategory _ (smallProperty (· ≠ (⊤ : WithTop SubP)))).ι).app C) ⋙
        mapHomotopyCategory ((pre e.hom).app C) := by
    rw [he_pre]
    exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
  change (mapHomotopyCategory ((pre (fullSubcategory _ (smallProperty (· ≠ (⊤ : WithTop SubP)))).ι).app C) ⋙
      mapHomotopyCategory ((pre e.hom).app C)).map u =
    (mapHomotopyCategory ((pre (fullSubcategory _ (smallProperty (· ≠ (⊤ : WithTop SubP)))).ι).app C) ⋙
      mapHomotopyCategory ((pre e.hom).app C)).map v
  rw [Functor.congr_hom hcomp_eq.symm u, Functor.congr_hom hcomp_eq.symm v, hpre]

/-- Main cube symmetry theorem in a pointed quasicategory with finite colimits:
for a double suspension cube `M : (Q ⊗ Q) ⟶ C` whose `a = 00` and `b = 00` faces are the same
suspension square `s₀`, whose `a = 11` face is `s₁`, whose `b = 11` face is `s₂`, and whose
remaining 12 vertices are zero objects, there is a homotopy `M ⟶ rot ≫ M` that is `𝟙_X` at
`(00, 00)` and `𝟙_{S₂}` at `(11, 11)`. -/
private theorem nerveVertex_rotSq2_eq (p : Sq2) (hp : rotSq2 p = p) :
    (smallNerveMap.{u} (orderIsoToHom rotSq2).monotone.functor).app (op ⦋0⦌)
      (nerveVertex (AsSmall.up.obj p)) = nerveVertex (AsSmall.up.obj p) :=
  ComposableArrows.ext₀ (congrArg AsSmall.up.obj hp)

private theorem doubleSuspensionCube_rot_id {C : SSet.{u}} [C.Quasicategory]
    (hC : IsPointed C) (hc : AdmitsFiniteColimits C)
    (M : smallNerve.{u} Sq2 ⟶ C)
    (hzero : ∀ p : Sq2, (p.1 = ⟨1, 0⟩ ∨ p.1 = ⟨0, 1⟩ ∨ p.2 = ⟨1, 0⟩ ∨ p.2 = ⟨0, 1⟩) →
      IsZero C (M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj p))))
    (hs₀_col : IsPushoutSquare (sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨0, 0⟩).monotone.functor ≫ M))
    (hs₀_row : IsPushoutSquare (sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨0, 0⟩).monotone.functor ≫ M))
    (hs₁ : IsPushoutSquare (sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨1, 1⟩).monotone.functor ≫ M)) :
    let M_rot : smallNerve.{u} Sq2 ⟶ C := smallNerveMap (orderIsoToHom rotSq2).monotone.functor ≫ M
    ∃ H : SSet.Homotopy M M_rot,
      natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Sq2))) =
        eqToHom (congrArg (fun v => mk (M.app (op ⦋0⦌) v)) (nerveVertex_rotSq2_eq _ rfl).symm) ∧
      natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨1, 1⟩⟩ : Sq2))) =
        eqToHom (congrArg (fun v => mk (M.app (op ⦋0⦌) v)) (nerveVertex_rotSq2_eq _ rfl).symm) := by
  intro M_rot
  have hKanM : IsPointwiseLeftKan (smallProperty isBaseSq2) M := by
    refine isPointwiseLeftKan_sq2 M (fun b hb => ?_) (fun a => ?_)
    · rcases b with ⟨b₁, b₂⟩
      fin_cases b₁ <;> fin_cases b₂
      · exact hs₀_row
      · refine isPushoutSquare_of_forall_isZero fun v => ?_
        obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
        obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
        have hv : v = squareShapeVertex i j := Prod.ext hi.symm hj.symm
        rw [hv]
        have hval : (sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨0, 1⟩).monotone.functor ≫ M).app
            (op ⦋0⦌) (squareShapeVertex i j) =
            M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ⟨⟨i, j⟩, ⟨0, 1⟩⟩)) := by
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sqIsoSmall_hom_app]
          exact congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
        rw [hval]
        exact hzero ⟨⟨i, j⟩, ⟨0, 1⟩⟩ (Or.inr (Or.inr (Or.inr rfl)))
      · refine isPushoutSquare_of_forall_isZero fun v => ?_
        obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
        obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
        have hv : v = squareShapeVertex i j := Prod.ext hi.symm hj.symm
        rw [hv]
        have hval : (sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨1, 0⟩).monotone.functor ≫ M).app
            (op ⦋0⦌) (squareShapeVertex i j) =
            M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ⟨⟨i, j⟩, ⟨1, 0⟩⟩)) := by
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sqIsoSmall_hom_app]
          exact congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
        rw [hval]
        exact hzero ⟨⟨i, j⟩, ⟨1, 0⟩⟩ (Or.inr (Or.inr (Or.inl rfl)))
      · exact (hb rfl).elim
    · rcases a with ⟨a₁, a₂⟩
      fin_cases a₁ <;> fin_cases a₂
      · exact hs₀_col
      · refine isPushoutSquare_of_forall_isZero fun v => ?_
        obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
        obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
        have hv : v = squareShapeVertex i j := Prod.ext hi.symm hj.symm
        rw [hv]
        have hval : (sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨0, 1⟩).monotone.functor ≫ M).app
            (op ⦋0⦌) (squareShapeVertex i j) =
            M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ⟨⟨0, 1⟩, ⟨i, j⟩⟩)) := by
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sqIsoSmall_hom_app]
          exact congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
        rw [hval]
        exact hzero ⟨⟨0, 1⟩, ⟨i, j⟩⟩ (Or.inr (Or.inl rfl))
      · refine isPushoutSquare_of_forall_isZero fun v => ?_
        obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
        obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
        have hv : v = squareShapeVertex i j := Prod.ext hi.symm hj.symm
        rw [hv]
        have hval : (sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨1, 0⟩).monotone.functor ≫ M).app
            (op ⦋0⦌) (squareShapeVertex i j) =
            M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ⟨⟨1, 0⟩, ⟨i, j⟩⟩)) := by
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sqIsoSmall_hom_app]
          exact congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
        rw [hval]
        exact hzero ⟨⟨1, 0⟩, ⟨i, j⟩⟩ (Or.inl rfl)
      · exact hs₁
  obtain ⟨z, hz⟩ := hC
  let X := M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Sq2)))
  obtain ⟨eXz, heXz₀, heXz₁⟩ := hz.2.exists_hom X
  let arrowXz : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm eXz
  let F_N : smallNerve.{u} RotP ⟶ C := smallNerveMap piMap.monotone.functor ≫ fin2Iso.hom ≫ arrowXz
  let F₀ : smallNerve.{u} SubP ⟶ C := smallNerveMap i₀Map.monotone.functor ≫ F_N
  obtain ⟨c₀, γ, hc0_c1_top, hc0_bot_val, hc1_bot_val, hc₀_base, hKan_c₀, hγ_top, hγ_bot⟩ :=
    exists_pi_cone_rot_id hc arrowXz
  let c₁ : smallNerve.{u} (WithTop SubP) ⟶ C :=
    smallNerveMap (orderIsoToHom rotTop).monotone.functor ≫ c₀
  have hc₁_eq : c₁ = smallNerveMap (orderIsoToHom rotTop).monotone.functor ≫ c₀ := rfl
  let M₀ : smallNerve.{u} SubP ⟶ C := smallNerveMap subToSq2.monotone.functor ≫ M
  let c_M : smallNerve.{u} (WithTop SubP) ⟶ C := smallNerveMap coneSubToSq2.monotone.functor ≫ M
  have hc_M_base : smallNerveMap incSubTop.monotone.functor ≫ c_M = M₀ := rfl
  have hKan_cM : IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop SubP))) c_M := by
    rw [isPointwiseLeftKan_iff_isLeftKanAt_of_not]
    intro d hd
    obtain rfl : d = ⊤ := not_not.mp hd
    have : coneSubToSq2.monotone.functor.Full :=
      ⟨fun {x y} f => ⟨homOfLE (by
        have hf : coneSubToSq2 x ≤ coneSubToSq2 y := leOfHom f
        cases x with
        | top =>
          cases y with
          | top => exact le_rfl
          | coe b =>
            have hb : isBaseSq2 (subToSq2 b) := (isBaseSq2_iff _).mpr ⟨b, rfl⟩
            have h1 : (⟨1, 1⟩ : Sq) ≤ (subToSq2 b).1 := hf.1
            have h1eq : (subToSq2 b).1 = ⟨1, 1⟩ :=
              le_antisymm (show (subToSq2 b).1.1 ≤ 1 ∧ (subToSq2 b).1.2 ≤ 1 from
                ⟨Fin.le_last _, Fin.le_last _⟩) h1
            exact (hb.1 h1eq).elim
        | coe a =>
          cases y with
          | top => exact le_top
          | coe b => exact WithTop.coe_le_coe.mpr ((subToSq2_le_iff a b).mp hf)),
        Subsingleton.elim _ _⟩⟩
    have : coneSubToSq2.monotone.functor.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    refine (isLeftKanAt_comp_iff_of_full (r := coneSubToSq2.monotone.functor)
      (P' := (· ≠ (⊤ : WithTop SubP))) (P := isBaseSq2) (e := ⊤)
      (fun z hz => by
        cases z with
        | top => exact (hz rfl).elim
        | coe a => exact (isBaseSq2_iff _).mpr ⟨a, rfl⟩)
      (fun y hy _ => by
        obtain ⟨a, rfl⟩ := (isBaseSq2_iff y).mp hy
        exact ⟨(a : WithTop SubP), by simp, rfl⟩) M).mpr ?_
    exact isPointwiseLeftKan_iff_isLeftKanAt.mp hKanM ⟨⟨1, 1⟩, ⟨1, 1⟩⟩
  -- Step 6: Compare `c_M` with `c₀` via `exists_homotopy_base_to_pi` and left Kan extension.
  have hbot_eq : M₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) =
      F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) := by
    have hFbot : F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) = X := by
      have hval : F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) =
          arrowXz.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
        dsimp only [F₀, F_N]
        rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
          ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        have h1 : (smallNerveMap piMap.monotone.functor).app (op ⦋0⦌)
            ((smallNerveMap i₀Map.monotone.functor).app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP)))) =
            nerveVertex (AsSmall.up.obj (0 : Fin 2)) := ComposableArrows.ext₀ rfl
        rw [h1, fin2Iso_hom_app]
      rw [hval]
      have h0 : SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ arrowXz =
          SSet.const X := by
        rw [← SSet.stdSimplex.δ_one_eq_const]
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, heXz₀, SSet.yonedaEquiv_const]
      have h0' := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ _ => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h0
      simpa [SSet.const_comp] using h0'
    exact hFbot.symm
  have hM_fin : ∀ x : SubP, x ≠ ⊥ →
      IsFinal C (M₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj x))) := by
    intro x hx
    induction x using WithBot.recBotCoe with
    | bot => exact (hx rfl).elim
    | coe a =>
      have hval : M₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (a : SubP))) =
          M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (subToSq2 (a : SubP)))) :=
        congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
      rw [hval]
      have hz' : IsZero C (M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (subToSq2 (a : SubP))))) := by
        refine hzero (subToSq2 (a : SubP)) ?_
        cases a with
        | mid k => fin_cases k <;> decide
        | top k => fin_cases k <;> decide
      exact hz'.2
  have hF_fin : ∀ x : SubP, x ≠ ⊥ →
      IsFinal C (F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj x))) := by
    intro x hx
    induction x using WithBot.recBotCoe with
    | bot => exact (hx rfl).elim
    | coe a =>
      have hFa : F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (a : SubP))) = z := by
        have hval : F₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (a : SubP))) =
            arrowXz.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
          dsimp only [F₀, F_N]
          rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
            ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
          have h1 : (smallNerveMap piMap.monotone.functor).app (op ⦋0⦌)
              ((smallNerveMap i₀Map.monotone.functor).app (op ⦋0⦌)
                (nerveVertex (AsSmall.up.obj (a : SubP)))) =
              nerveVertex (AsSmall.up.obj (1 : Fin 2)) := by
            apply ComposableArrows.ext₀
            cases a <;> rfl
          rw [h1, fin2Iso_hom_app]
        rw [hval]
        have h1 : SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ arrowXz =
            SSet.const z := by
          rw [← SSet.stdSimplex.δ_zero_eq_const]
          apply SSet.yonedaEquiv.injective
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, heXz₁, SSet.yonedaEquiv_const]
        have h1' := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ _ => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
        simpa [SSet.const_comp] using h1'
      rw [hFa]
      exact hz.2
  obtain ⟨H_base, hH_base_bot, hH_base_iso⟩ :=
    exists_homotopy_base_to_pi M₀ F₀ hbot_eq hM_fin hF_fin
  have : incSubTop.monotone.functor.Full :=
    ⟨fun f => ⟨homOfLE (WithTop.coe_le_coe.mp (leOfHom f)), Subsingleton.elim _ _⟩⟩
  have : incSubTop.monotone.functor.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hjSub : IsFullInclusion (smallFunctor.{u} incSubTop.monotone.functor)
      (smallProperty (· ≠ (⊤ : WithTop SubP))) :=
    isFullInclusion_smallFunctor (fun _ _ h => WithTop.coe_injective h)
      (fun d => by
        cases d with
        | top => exact ⟨fun h => (h rfl).elim, fun ⟨_, ha⟩ => by cases ha⟩
        | coe a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ h => by cases h⟩)
  obtain ⟨Φ_H, hΦ_H⟩ := hjSub.exists_homotopy (G := c₀) hKan_cM
    (homotopyCast hc_M_base.symm hc₀_base.symm H_base)
  obtain ⟨H_base_inv, hH_base_inv⟩ := exists_natTransHom_eq (inv (natTransHom H_base))
  obtain ⟨Φ_inv_H, hΦ_inv_H⟩ := hjSub.exists_homotopy (G := c_M) hKan_c₀
    (homotopyCast hc₀_base.symm hc_M_base.symm H_base_inv)
  let φ : functorHomotopyObj c_M ⟶ functorHomotopyObj c₀ := natTransHom Φ_H
  let φ_inv : functorHomotopyObj c₀ ⟶ functorHomotopyObj c_M := natTransHom Φ_inv_H
  have hΦ_H_h : smallNerveMap incSubTop.monotone.functor ▷ Δ[1] ≫ Φ_H.h = H_base.h :=
    hΦ_H.trans (homotopyCast_h _ _ _)
  have hΦ_inv_H_h : smallNerveMap incSubTop.monotone.functor ▷ Δ[1] ≫ Φ_inv_H.h = H_base_inv.h :=
    hΦ_inv_H.trans (homotopyCast_h _ _ _)
  have hφ_res : natTransWhiskerLeft (smallNerveMap.{u} incSubTop.monotone.functor) hc_M_base hc₀_base φ =
      natTransHom H_base :=
    natTransWhiskerLeft_natTransHom _ hc_M_base hc₀_base Φ_H H_base hΦ_H_h.symm
  have hφ_inv_res : natTransWhiskerLeft (smallNerveMap.{u} incSubTop.monotone.functor) hc₀_base hc_M_base φ_inv =
      inv (natTransHom H_base) := by
    rw [← hH_base_inv]
    exact natTransWhiskerLeft_natTransHom _ hc₀_base hc_M_base Φ_inv_H H_base_inv hΦ_inv_H_h.symm
  have hφ_iso : IsIso φ := by
    refine ⟨φ_inv, eq_of_whiskerLeft_incSubTop hc_M_base hc_M_base hKan_cM ?_,
      eq_of_whiskerLeft_incSubTop hc₀_base hc₀_base hKan_c₀ ?_⟩
    · rw [natTransWhiskerLeft_comp _ hc_M_base hc₀_base hc_M_base φ φ_inv, hφ_res, hφ_inv_res,
        IsIso.hom_inv_id, natTransWhiskerLeft_id]
    · rw [natTransWhiskerLeft_comp _ hc₀_base hc_M_base hc₀_base φ_inv φ, hφ_inv_res, hφ_res,
        IsIso.inv_hom_id, natTransWhiskerLeft_id]
  -- Step 7: Form `ψ = φ ≫ γ ≫ (rotTop ≫ φ)⁻¹ : c_M ⟶ c_{M_rot}` and extend from `SubP` to `Sq2`.
  let c_M_rot : smallNerve.{u} (WithTop SubP) ⟶ C := smallNerveMap coneSubToSq2.monotone.functor ≫ M_rot
  have hc_M_rot_eq : smallNerveMap (orderIsoToHom rotTop).monotone.functor ≫ c_M = c_M_rot := by
    change (smallNerveMap (orderIsoToHom rotTop).monotone.functor ≫
      smallNerveMap coneSubToSq2.monotone.functor) ≫ M =
      (smallNerveMap coneSubToSq2.monotone.functor ≫ smallNerveMap (orderIsoToHom rotSq2).monotone.functor) ≫ M
    congr 1
    apply smallNerve_hom_ext
    intro v
    obtain ⟨⟨x⟩, rfl⟩ := nerveVertex_surjective v
    exact ComposableArrows.ext₀ (congrArg AsSmall.up.obj (rotSq2_comp_coneSubToSq2 x).symm)
  let φ_rot : functorHomotopyObj c_M_rot ⟶ functorHomotopyObj c₁ :=
    natTransWhiskerLeft (smallNerveMap.{u} (orderIsoToHom rotTop).monotone.functor) hc_M_rot_eq hc₁_eq.symm φ
  have : IsIso φ_rot := by
    rw [isIso_iff_isIso_natTransComponent]
    intro v
    have hcomp := natTransComponent_whiskerLeft_eq (smallNerveMap.{u} (orderIsoToHom rotTop).monotone.functor)
      hc_M_rot_eq hc₁_eq.symm φ v
    rw [hcomp]
    have : IsIso (natTransComponent φ ((smallNerveMap.{u} (orderIsoToHom rotTop).monotone.functor).app (op ⦋0⦌) v)) :=
      (isIso_iff_isIso_natTransComponent φ).mp hφ_iso _
    infer_instance
  let ψ : functorHomotopyObj c_M ⟶ functorHomotopyObj c_M_rot := φ ≫ γ ≫ inv φ_rot
  have hc_M_rot_top : c_M_rot.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
      c_M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) :=
    congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hc_M_rot_bot : c_M_rot.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
      c_M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) :=
    congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hψ_top : natTransComponent ψ (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
      eqToHom (congrArg mk hc_M_rot_top.symm) := by
    have hrot_top : (smallNerveMap.{u} (orderIsoToHom rotTop).monotone.functor).app (op ⦋0⦌)
        (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
        nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)) := ComposableArrows.ext₀ rfl
    have hφ_rot_top : natTransComponent φ_rot (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
        eqToHom (congrArg mk hc_M_rot_top) ≫
        natTransComponent φ (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) ≫
        eqToHom (congrArg mk hc0_c1_top) := by
      have h1 := natTransComponent_whiskerLeft_eq (smallNerveMap.{u} (orderIsoToHom rotTop).monotone.functor)
        hc_M_rot_eq hc₁_eq.symm φ (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))
      rw [h1, natTransComponent_eq_of_vertex_eq φ hrot_top]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hφ_top_iso : IsIso (natTransComponent φ (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) :=
      (isIso_iff_isIso_natTransComponent φ).mp hφ_iso _
    have hinv_top : natTransComponent (inv φ_rot) (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
        eqToHom (congrArg mk hc0_c1_top.symm) ≫
        inv (natTransComponent φ (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) ≫
        eqToHom (congrArg mk hc_M_rot_top.symm) := by
      have hcomp := congrArg (natTransComponent · (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))))
        (IsIso.hom_inv_id φ_rot)
      rw [natTransComponent_comp, natTransComponent_id, hφ_rot_top] at hcomp
      have h2 := congrArg (inv (natTransComponent φ (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) ≫
        eqToHom (congrArg mk hc_M_rot_top.symm) ≫ ·) hcomp
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        IsIso.inv_hom_id_assoc, Category.comp_id] at h2
      have h3 := congrArg (eqToHom (congrArg mk hc0_c1_top.symm) ≫ ·) h2
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h3
    rw [natTransComponent_comp, natTransComponent_comp, hγ_top, hinv_top]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, IsIso.hom_inv_id_assoc]
  have hψ_bot : natTransComponent ψ (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
      eqToHom (congrArg mk hc_M_rot_bot.symm) := by
    have hM_bot_eq : c_M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
        c₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) :=
      (show c_M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
        M₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) from rfl).trans
        (hbot_eq.trans hc0_bot_val.symm)
    have hφ_bot : natTransComponent φ (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
        eqToHom (congrArg mk hM_bot_eq) := by
      have h1 := congrArg (natTransComponent · (nerveVertex (AsSmall.up.obj (⊥ : SubP)))) hφ_res
      rw [hH_base_bot, natTransComponent_whiskerLeft_eq] at h1
      have hinc : (smallNerveMap.{u} incSubTop.monotone.functor).app (op ⦋0⦌)
          (nerveVertex (AsSmall.up.obj (⊥ : SubP))) =
          nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP)) := ComposableArrows.ext₀ rfl
      rw [natTransComponent_eq_of_vertex_eq φ hinc] at h1
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h1
      have h2 := congrArg (eqToHom (congrArg mk
        (show c_M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
          M₀.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⊥ : SubP))) from rfl)) ≫ · ≫
        eqToHom (congrArg mk hc0_bot_val.symm)) h1
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h2
    have hrot_bot : (smallNerveMap.{u} (orderIsoToHom rotTop).monotone.functor).app (op ⦋0⦌)
        (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
        nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP)) := ComposableArrows.ext₀ rfl
    have hMrot_c1_bot : c_M_rot.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
        c₁.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) :=
      hc_M_rot_bot.trans (hM_bot_eq.trans (hc0_bot_val.trans hc1_bot_val.symm))
    have hφ_rot_bot : natTransComponent φ_rot (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
        eqToHom (congrArg mk hMrot_c1_bot) := by
      have h1 := natTransComponent_whiskerLeft_eq (smallNerveMap.{u} (orderIsoToHom rotTop).monotone.functor)
        hc_M_rot_eq hc₁_eq.symm φ (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP)))
      rw [h1, natTransComponent_eq_of_vertex_eq φ hrot_bot, hφ_bot]
      simp only [eqToHom_trans]
    have hinv_bot : natTransComponent (inv φ_rot) (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))) =
        eqToHom (congrArg mk hMrot_c1_bot.symm) := by
      have hcomp := congrArg (natTransComponent · (nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP))))
        (IsIso.hom_inv_id φ_rot)
      rw [natTransComponent_comp, natTransComponent_id, hφ_rot_bot] at hcomp
      have h2 := congrArg (eqToHom (congrArg mk hMrot_c1_bot.symm) ≫ ·) hcomp
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Category.comp_id] using h2
    rw [natTransComponent_comp, natTransComponent_comp, hφ_bot, hγ_bot, hinv_bot,
      eqToHom_trans, eqToHom_trans]
  -- Extend `ψ|_{SubP}` along `subToSq2 : SubP ↪ Sq2` using `hKanM`.
  have : subToSq2.monotone.functor.Full :=
    ⟨fun f => ⟨homOfLE ((subToSq2_le_iff _ _).mp (leOfHom f)), Subsingleton.elim _ _⟩⟩
  have : subToSq2.monotone.functor.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hjSq2 : IsFullInclusion (smallFunctor.{u} subToSq2.monotone.functor)
      (smallProperty isBaseSq2) :=
    isFullInclusion_smallFunctor subToSq2_injective (fun p => isBaseSq2_iff p)
  let ψ_sub : functorHomotopyObj M₀ ⟶ functorHomotopyObj (smallNerveMap subToSq2.monotone.functor ≫ M_rot) :=
    natTransWhiskerLeft (smallNerveMap.{u} incSubTop.monotone.functor) hc_M_base rfl ψ
  obtain ⟨H_sub, hH_sub⟩ := exists_natTransHom_eq ψ_sub
  obtain ⟨H, hH⟩ := hjSq2.exists_homotopy (G := M_rot) hKanM H_sub
  refine ⟨H, ?_, ?_⟩
  · have h1 := congrArg (natTransComponent · (nerveVertex (AsSmall.up.obj (⊥ : SubP))))
      ((natTransWhiskerLeft_natTransHom (smallNerveMap.{u} subToSq2.monotone.functor)
        rfl rfl H H_sub hH.symm).trans hH_sub)
    rw [natTransComponent_whiskerLeft_eq] at h1
    have h2 : natTransComponent ψ_sub (nerveVertex (AsSmall.up.obj (⊥ : SubP))) = _ :=
      natTransComponent_whiskerLeft_eq (smallNerveMap.{u} incSubTop.monotone.functor)
        hc_M_base rfl ψ (nerveVertex (AsSmall.up.obj (⊥ : SubP)))
    have hinc : (smallNerveMap.{u} incSubTop.monotone.functor).app (op ⦋0⦌)
        (nerveVertex (AsSmall.up.obj (⊥ : SubP))) =
        nerveVertex (AsSmall.up.obj ((⊥ : SubP) : WithTop SubP)) := ComposableArrows.ext₀ rfl
    rw [natTransComponent_eq_of_vertex_eq ψ hinc, hψ_bot] at h2
    rw [h2] at h1
    have hv : (smallNerveMap.{u} subToSq2.monotone.functor).app (op ⦋0⦌)
        (nerveVertex (AsSmall.up.obj (⊥ : SubP))) =
        nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Sq2)) := ComposableArrows.ext₀ rfl
    rw [natTransComponent_eq_of_vertex_eq (natTransHom H) hv] at h1
    simp only [eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at h1
    have h3 := congrArg (eqToHom (congrArg (fun v => mk (M.app (op ⦋0⦌) v)) hv.symm) ≫ · ≫
      eqToHom (congrArg (fun v => mk (M_rot.app (op ⦋0⦌) v)) hv)) h1
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] at h3
    exact h3.trans ((eqToHom_trans_assoc _ _ _).trans (eqToHom_trans _ _))
  · have hres_eq : natTransWhiskerLeft (smallNerveMap.{u} incSubTop.monotone.functor) rfl rfl
        (natTransWhiskerLeft (smallNerveMap.{u} coneSubToSq2.monotone.functor) rfl rfl
          (natTransHom H)) =
        natTransWhiskerLeft (smallNerveMap.{u} incSubTop.monotone.functor) rfl rfl ψ := by
      rw [← natTransWhiskerLeft_comp_functor (smallNerveMap.{u} incSubTop.monotone.functor)
        (smallNerveMap.{u} coneSubToSq2.monotone.functor) rfl rfl rfl rfl rfl rfl]
      exact (natTransWhiskerLeft_natTransHom (smallNerveMap.{u} subToSq2.monotone.functor)
        rfl rfl H H_sub hH.symm).trans hH_sub
    have hcone_eq := eq_of_whiskerLeft_incSubTop rfl rfl hKan_cM hres_eq
    have htop := congrArg (natTransComponent · (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP)))) hcone_eq
    rw [natTransComponent_whiskerLeft_eq, hψ_top] at htop
    have hv : (smallNerveMap.{u} coneSubToSq2.monotone.functor).app (op ⦋0⦌)
        (nerveVertex (AsSmall.up.obj (⊤ : WithTop SubP))) =
        nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨1, 1⟩⟩ : Sq2)) := ComposableArrows.ext₀ rfl
    rw [natTransComponent_eq_of_vertex_eq (natTransHom H) hv] at htop
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at htop
    have h3 := congrArg (eqToHom (congrArg (fun v => mk (M.app (op ⦋0⦌) v)) hv.symm) ≫ · ≫
      eqToHom (congrArg (fun v => mk (M_rot.app (op ⦋0⦌) v)) hv)) htop
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] at h3
    exact h3

/-! ### Part 5: Duality and double loop symmetry in `Fun(D, D)` -/

/-- Turn a family of squares `f : K ⟶ (ihom Q).obj D` into a vertex of `(ihom Q).obj (Fun(K, D))`. -/
@[expose] noncomputable def familyToSquareVertex {K D : SSet.{u}}
    (f : K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D) :
    ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj ((ihom K).obj D)) _⦋0⦌ :=
  functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ((ihom K).obj D)
    (curry ((β_ K ((Δ[1] : SSet.{u}) ⊗ Δ[1])).hom ≫ uncurry f))

/-- Evaluating `familyToSquareVertex f` at a vertex `v` of `Q` yields `f ≫ evalAtVertex v D`. -/
theorem familyToSquareVertex_evalAtVertex {K D : SSet.{u}}
    (f : K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D)
    (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
    (evalAtVertex v ((ihom K).obj D)).app (op ⦋0⦌) (familyToSquareVertex f) =
      functionSpaceVertexEquiv K D (f ≫ evalAtVertex v D) := by
  dsimp only [familyToSquareVertex]
  rw [evalAtVertex_app_functionSpaceVertexEquiv]
  apply (functionSpaceVertexEquiv K D).symm.injective
  rw [Equiv.symm_apply_apply,
    LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry]
  have hswap : lift (𝟙 K) (SSet.const v) ≫ (β_ K ((Δ[1] : SSet.{u}) ⊗ Δ[1])).hom =
      lift (SSet.const v) (𝟙 K) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  rw [← Category.assoc, hswap, comp_evalAtVertex]

private theorem familyToSquareVertex_evalAtDomain {K D : SSet.{u}}
    (f : K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D) (k : K _⦋0⦌) :
    (functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ((ihom K).obj D)).symm
        (familyToSquareVertex f) ≫ evalAtVertex k D =
      (functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) D).symm (f.app (op ⦋0⦌) k) := by
  dsimp only [familyToSquareVertex]
  rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry,
    LocalEquivalences.functionSpaceVertexEquiv_symm_app]
  have hswap : lift (SSet.const k) (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])) ≫
      (β_ K ((Δ[1] : SSet.{u}) ⊗ Δ[1])).hom =
      lift (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])) (SSet.const k) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  rw [← Category.assoc, hswap]

/-- Pre-whiskering `familyToSquareVertex` along `a : L ⟶ K`. -/
theorem familyToSquareVertex_pre {L K D : SSet.{u}} (a : L ⟶ K)
    (f : K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D) :
    ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map ((pre a).app D)).app (op ⦋0⦌) (familyToSquareVertex f) =
      familyToSquareVertex (a ≫ f) := by
  dsimp only [familyToSquareVertex]
  rw [functionSpaceVertexEquiv_post]
  congr 1

/-- Post-whiskering `familyToSquareVertex` along `k : D ⟶ D'`. -/
theorem familyToSquareVertex_post {K D D' : SSet.{u}} (k : D ⟶ D')
    (f : K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D) :
    ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map ((ihom K).map k)).app (op ⦋0⦌) (familyToSquareVertex f) =
      familyToSquareVertex (f ≫ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map k) := by
  dsimp only [familyToSquareVertex]
  rw [functionSpaceVertexEquiv_post]
  congr 1

/-- Transposing `familyToSquareVertex` swaps the square coordinates. -/
theorem familyToSquareVertex_swap {K D : SSet.{u}}
    (f : K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D) :
    ((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app ((ihom K).obj D)).app (op ⦋0⦌)
        (familyToSquareVertex f) =
      familyToSquareVertex (f ≫ (pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app D) := by
  dsimp only [familyToSquareVertex]
  rw [functionSpaceVertexEquiv_pre]
  congr 1

/-- A family of loop squares `f : K ⟶ (ihom Q).obj D` defines a loop square in `Fun(K, D)`. -/
theorem isLoopSquare_familyToSquareVertex {K D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsPullbacks D) (f : K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D)
    (hf : ∀ k : K _⦋0⦌, IsLoopSquare ((f ≫ evalAtVertex (squareShapeVertex 0 0) D).app (op ⦋0⦌) k)
      ((f ≫ evalAtVertex (squareShapeVertex 1 1) D).app (op ⦋0⦌) k) (f.app (op ⦋0⦌) k)) :
    IsLoopSquare (functionSpaceVertexEquiv K D (f ≫ evalAtVertex (squareShapeVertex 0 0) D))
      (functionSpaceVertexEquiv K D (f ≫ evalAtVertex (squareShapeVertex 1 1) D))
      (familyToSquareVertex f) := by
  have : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  have hzero (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌)
      (hv : ∀ k : K _⦋0⦌, IsZero D ((f ≫ evalAtVertex v D).app (op ⦋0⦌) k)) :
      IsZero ((ihom K).obj D) ((evalAtVertex v ((ihom K).obj D)).app (op ⦋0⦌)
        (familyToSquareVertex f)) := by
    rw [familyToSquareVertex_evalAtVertex]
    refine ⟨(isInitial_iff_isColimitDiagram_empty _).mpr ?_,
      SliceClassification.isFinal_functor_of_pointwise fun k => ?_⟩
    · have hcol (k : K _⦋0⦌) : IsColimitDiagram
          (((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
            SSet.const (functionSpaceVertexEquiv K D (f ≫ evalAtVertex v D))) ≫
            evalAtVertex k D) := by
        rw [Category.assoc, SSet.const_comp, evalAtVertex_app_functionSpaceVertexEquiv]
        exact (isInitial_iff_isColimitDiagram_empty _).mp (hv k).1
      exact (isColimitDiagram_functorSimplicialSet_iff _
        fun k => ⟨_, (Category.assoc _ _ _).symm, hcol k⟩).mpr hcol
    · rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact (hv k).2
  refine ⟨⟨familyToSquareVertex_evalAtVertex f _, familyToSquareVertex_evalAtVertex f _,
    hzero _ fun k => (hf k).one_zero, hzero _ fun k => (hf k).zero_one⟩, ?_⟩
  rw [IsPullbackSquare]
  refine (isLimitDiagram_functor_iff _ fun _ => hD _).mpr fun k => ?_
  rw [Category.assoc, familyToSquareVertex_evalAtDomain]
  exact (hf k).isPullbackSquare

/-- Post-composing a natural transformation `φ : a ⟶ b` with a family of squares `s` induces a
map of squares between `familyToSquareVertex (a ≫ s)` and `familyToSquareVertex (b ≫ s)`. -/
theorem hasSquareMap_comp_family {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {a b : K ⟶ C} (φ : functorHomotopyObj a ⟶ functorHomotopyObj b)
    (s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D) :
    HasSquareMap (familyToSquareVertex (a ≫ s)) (familyToSquareVertex (b ≫ s))
      (natTransWhiskerRight (s ≫ evalAtVertex (squareShapeVertex 0 0) D)
        (Category.assoc a s _).symm (Category.assoc b s _).symm φ)
      (natTransWhiskerRight (s ≫ evalAtVertex (squareShapeVertex 1 1) D)
        (Category.assoc a s _).symm (Category.assoc b s _).symm φ) := by
  let Q : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  obtain ⟨H, rfl⟩ := exists_natTransHom_eq φ
  let H' : SSet.Homotopy (a ≫ s) (b ≫ s) := homotopyPostcomp s H
  let Hq : SSet.Homotopy ((functionSpaceVertexEquiv Q ((ihom K).obj D)).symm
      (familyToSquareVertex (a ≫ s)))
      ((functionSpaceVertexEquiv Q ((ihom K).obj D)).symm
        (familyToSquareVertex (b ≫ s))) :=
    { h := curry ((α_ K Q (Δ[1] : SSet.{u})).inv ≫
        ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom ≫
        (Q ◁ H'.h) ≫ uncurry (𝟙 ((ihom Q).obj D)))
      h₀ := by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, familyToSquareVertex, Equiv.symm_apply_apply]
        change _ = uncurry (curry ((β_ K Q).hom ≫ uncurry (a ≫ s)))
        rw [uncurry_curry]
        have hlift : (K ◁ SSet.ι₀) ≫ (α_ K Q (Δ[1] : SSet.{u})).inv ≫
            ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom ≫
            (Q ◁ H'.h) = (β_ K Q).hom ≫ (Q ◁ (a ≫ s)) := by
          have h1 : (K ◁ SSet.ι₀) ≫ (α_ K Q (Δ[1] : SSet.{u})).inv ≫
              ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom =
              (β_ K Q).hom ≫ (Q ◁ SSet.ι₀) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₀]
            · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
          calc (K ◁ SSet.ι₀) ≫ (α_ K Q (Δ[1] : SSet.{u})).inv ≫
                ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom ≫ (Q ◁ H'.h)
              = ((K ◁ SSet.ι₀) ≫ (α_ K Q (Δ[1] : SSet.{u})).inv ≫
                ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom) ≫ (Q ◁ H'.h) := by
                  simp only [Category.assoc]
            _ = (β_ K Q).hom ≫ (Q ◁ SSet.ι₀) ≫ (Q ◁ H'.h) := by rw [h1, Category.assoc]
            _ = (β_ K Q).hom ≫ (Q ◁ (a ≫ s)) := by
                  rw [← whiskerLeft_comp, show SSet.ι₀ ≫ H'.h = a ≫ s from H'.h₀]
        calc (K ◁ SSet.ι₀) ≫ ((α_ K Q (Δ[1] : SSet.{u})).inv ≫
              ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom ≫
              (Q ◁ H'.h) ≫ uncurry (𝟙 ((ihom Q).obj D)))
            = ((K ◁ SSet.ι₀) ≫ (α_ K Q (Δ[1] : SSet.{u})).inv ≫
              ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom ≫
              (Q ◁ H'.h)) ≫ uncurry (𝟙 ((ihom Q).obj D)) := by simp only [Category.assoc]
          _ = ((β_ K Q).hom ≫ (Q ◁ (a ≫ s))) ≫ uncurry (𝟙 ((ihom Q).obj D)) := by rw [hlift]
          _ = (β_ K Q).hom ≫ uncurry (a ≫ s) := by rfl
      h₁ := by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, familyToSquareVertex, Equiv.symm_apply_apply]
        change _ = uncurry (curry ((β_ K Q).hom ≫ uncurry (b ≫ s)))
        rw [uncurry_curry]
        have hlift : (K ◁ SSet.ι₁) ≫ (α_ K Q (Δ[1] : SSet.{u})).inv ≫
            ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom ≫
            (Q ◁ H'.h) = (β_ K Q).hom ≫ (Q ◁ (b ≫ s)) := by
          have h1 : (K ◁ SSet.ι₁) ≫ (α_ K Q (Δ[1] : SSet.{u})).inv ≫
              ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom =
              (β_ K Q).hom ≫ (Q ◁ SSet.ι₁) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₁]
            · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
          calc (K ◁ SSet.ι₁) ≫ (α_ K Q (Δ[1] : SSet.{u})).inv ≫
                ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom ≫ (Q ◁ H'.h)
              = ((K ◁ SSet.ι₁) ≫ (α_ K Q (Δ[1] : SSet.{u})).inv ≫
                ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom) ≫ (Q ◁ H'.h) := by
                  simp only [Category.assoc]
            _ = (β_ K Q).hom ≫ (Q ◁ SSet.ι₁) ≫ (Q ◁ H'.h) := by rw [h1, Category.assoc]
            _ = (β_ K Q).hom ≫ (Q ◁ (b ≫ s)) := by
                  rw [← whiskerLeft_comp, show SSet.ι₁ ≫ H'.h = b ≫ s from H'.h₁]
        calc (K ◁ SSet.ι₁) ≫ ((α_ K Q (Δ[1] : SSet.{u})).inv ≫
              ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom ≫
              (Q ◁ H'.h) ≫ uncurry (𝟙 ((ihom Q).obj D)))
            = ((K ◁ SSet.ι₁) ≫ (α_ K Q (Δ[1] : SSet.{u})).inv ≫
              ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫ (α_ Q K (Δ[1] : SSet.{u})).hom ≫
              (Q ◁ H'.h)) ≫ uncurry (𝟙 ((ihom Q).obj D)) := by simp only [Category.assoc]
          _ = ((β_ K Q).hom ≫ (Q ◁ (b ≫ s))) ≫ uncurry (𝟙 ((ihom Q).obj D)) := by rw [hlift]
          _ = (β_ K Q).hom ≫ uncurry (b ≫ s) := by rfl
      rel := ((Subcomplex.isInitialBot (X := Q)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  let e : Edge (familyToSquareVertex (a ≫ s)) (familyToSquareVertex (b ≫ s)) :=
    Edge.mk (SSet.yonedaEquiv (curry Hq.h))
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const,
          HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
        exact (congrArg (functionSpaceVertexEquiv Q ((ihom K).obj D)) Hq.h₀).trans
          (Equiv.apply_symm_apply _ _))
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const,
          HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
        exact (congrArg (functionSpaceVertexEquiv Q ((ihom K).obj D)) Hq.h₁).trans
          (Equiv.apply_symm_apply _ _))
  have hmap (v : Q _⦋0⦌) :
      (e.map (evalAtVertex v ((ihom K).obj D))).edge =
        SSet.yonedaEquiv (curry (homotopyPostcomp (s ≫ evalAtVertex v D) H).h) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry Hq.h)) ≫ evalAtVertex v ((ihom K).obj D) =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry (homotopyPostcomp (s ≫ evalAtVertex v D) H).h))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, comp_evalAtVertex]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, uncurry_curry]
    have h1 : (K ◁ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))) ≫
        (α_ K Q (Δ[1] : SSet.{u})).inv ≫ ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫
        (α_ Q K (Δ[1] : SSet.{u})).hom ≫ (Q ◁ H'.h) =
        lift (SSet.const v) H'.h := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · have hsnd : (K ◁ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))) ≫
            (α_ K Q (Δ[1] : SSet.{u})).inv ≫ ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫
            (α_ Q K (Δ[1] : SSet.{u})).hom ≫ snd Q (K ⊗ (Δ[1] : SSet.{u})) = 𝟙 (K ⊗ (Δ[1] : SSet.{u})) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        calc (K ◁ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))) ≫
              (α_ K Q (Δ[1] : SSet.{u})).inv ≫ ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫
              (α_ Q K (Δ[1] : SSet.{u})).hom ≫ (Q ◁ H'.h) ≫ snd Q _
            = ((K ◁ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))) ≫
                (α_ K Q (Δ[1] : SSet.{u})).inv ≫ ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫
                (α_ Q K (Δ[1] : SSet.{u})).hom ≫ snd Q (K ⊗ (Δ[1] : SSet.{u}))) ≫ H'.h := by
                simp only [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
          _ = lift (SSet.const v) H'.h ≫ snd Q _ := by rw [hsnd, Category.id_comp, CartesianMonoidalCategory.lift_snd]
    calc (K ◁ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))) ≫
          ((α_ K Q (Δ[1] : SSet.{u})).inv ≫ ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫
          (α_ Q K (Δ[1] : SSet.{u})).hom ≫ (Q ◁ H'.h) ≫ uncurry (𝟙 ((ihom Q).obj D)))
        = ((K ◁ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))) ≫
          (α_ K Q (Δ[1] : SSet.{u})).inv ≫ ((β_ K Q).hom ▷ (Δ[1] : SSet.{u})) ≫
          (α_ Q K (Δ[1] : SSet.{u})).hom ≫ (Q ◁ H'.h)) ≫ uncurry (𝟙 ((ihom Q).obj D)) := by
            simp only [Category.assoc]
      _ = lift (SSet.const v) H'.h ≫ uncurry (𝟙 ((ihom Q).obj D)) := by rw [h1]
      _ = H'.h ≫ evalAtVertex v D := by
            have hfac : lift (SSet.const v) H'.h = H'.h ≫ lift (SSet.const v) (𝟙 _) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
            rw [hfac, Category.assoc, ← comp_evalAtVertex, Category.id_comp]
      _ = (homotopyPostcomp (s ≫ evalAtVertex v D) H).h := rfl
  let H0 : SSet.Homotopy ((a ≫ s) ≫ evalAtVertex (squareShapeVertex 0 0) D)
      ((b ≫ s) ≫ evalAtVertex (squareShapeVertex 0 0) D) :=
    homotopyCast (Category.assoc a s _).symm (Category.assoc b s _).symm
      (homotopyPostcomp (s ≫ evalAtVertex (squareShapeVertex 0 0) D) H)
  let H1 : SSet.Homotopy ((a ≫ s) ≫ evalAtVertex (squareShapeVertex 1 1) D)
      ((b ≫ s) ≫ evalAtVertex (squareShapeVertex 1 1) D) :=
    homotopyCast (Category.assoc a s _).symm (Category.assoc b s _).symm
      (homotopyPostcomp (s ≫ evalAtVertex (squareShapeVertex 1 1) D) H)
  refine ⟨e, natTransEdge H0, natTransEdge H1, ?_, ?_, ?_, ?_⟩
  · exact (hmap _).trans (congrArg (fun u => SSet.yonedaEquiv (curry u)) (homotopyCast_h _ _ _).symm)
  · exact (hmap _).trans (congrArg (fun u => SSet.yonedaEquiv (curry u)) (homotopyCast_h _ _ _).symm)
  · exact (natTransWhiskerRight_natTransHom (s ≫ evalAtVertex (squareShapeVertex 0 0) D)
      (Category.assoc a s _).symm (Category.assoc b s _).symm H H0 (homotopyCast_h _ _ _)).symm
  · exact (natTransWhiskerRight_natTransHom (s ≫ evalAtVertex (squareShapeVertex 1 1) D)
      (Category.assoc a s _).symm (Category.assoc b s _).symm H H1 (homotopyCast_h _ _ _)).symm

private theorem opEdge_surjective {C : SSet.{u}} {y z : C _⦋0⦌} :
    Function.Surjective (opEdge (x := y) (y := z)) :=
  fun g => ⟨.mk (SSet.opObjEquiv g.edge) (by simp [SSet.δ_opObjEquiv, g.tgt_eq])
    (by simp [SSet.δ_opObjEquiv, g.src_eq]), Edge.ext (Equiv.symm_apply_apply _ _)⟩

private theorem homMk_opEdge_comp_iff {C : SSet.{u}} [C.Quasicategory] {a b c : C _⦋0⦌}
    {f : Edge a b} {g : Edge b c} {h : Edge a c} :
    homMk (opEdge g) ≫ homMk (opEdge f) = homMk (opEdge h) ↔ homMk f ≫ homMk g = homMk h := by
  have : C.op.Quasicategory := quasicategory_op
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq w
    refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.opObjEquiv t.simplex) ?_ ?_ ?_) <;>
      rw [SSet.δ_opObjEquiv]
    · exact congrArg SSet.opObjEquiv t.d₀
    · exact congrArg SSet.opObjEquiv t.d₂
    · exact congrArg SSet.opObjEquiv t.d₁
  · obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq w
    refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.opObjEquiv.symm t.simplex) ?_ ?_ ?_) <;>
      rw [SSet.op_δ, Equiv.apply_symm_apply]
    · exact congrArg SSet.opObjEquiv.symm t.d₀
    · exact congrArg SSet.opObjEquiv.symm t.d₂
    · exact congrArg SSet.opObjEquiv.symm t.d₁

private theorem homMk_opEdge_eq_iff {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌}
    {f g : Edge a b} :
    homMk (opEdge f) = homMk (opEdge g) ↔ homMk f = homMk g := by
  have hop_id : opEdge (Edge.id a) = Edge.id (SSet.opObjEquiv.symm a) := by
    apply Edge.ext
    change SSet.opObjEquiv.symm (C.map (SimplexCategory.σ (0 : Fin 1)).op a) =
      SSet.opObjEquiv.symm (C.map (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1))).op a)
    have hσeq : SimplexCategory.σ (0 : Fin 1) =
        SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) := by
      ext i
      exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    conv_lhs => rw [hσeq]
  have h1 : homMk (opEdge (Edge.id a)) = 𝟙 (mk (SSet.opObjEquiv.symm a)) := by
    rw [hop_id]; exact HomotopyCategory.homMk_id _
  have h2 : homMk (Edge.id a) = 𝟙 (mk a) := HomotopyCategory.homMk_id _
  have := homMk_opEdge_comp_iff (f := Edge.id a) (g := f) (h := g)
  rw [h1, h2, Category.comp_id, Category.id_comp] at this
  exact this

private theorem hasSquareMap_squaresOpIso_iff {C : SSet.{u}} [C.Quasicategory]
    {q q' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    {X X' Y Y' : C _⦋0⦌} {a : Edge X X'} {b : Edge Y Y'} :
    HasSquareMap ((squaresOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm q'))
      ((squaresOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm q))
      (homMk (opEdge b)) (homMk (opEdge a)) ↔
    HasSquareMap q q' (homMk a) (homMk b) := by
  have : C.op.Quasicategory := quasicategory_op
  constructor
  · rintro ⟨e, b', a', hb', ha', hbeq, haeq⟩
    let e0 : Edge (SSet.opObjEquiv.symm q') (SSet.opObjEquiv.symm q) :=
      Edge.mk ((squaresOpIso C).inv.app (op ⦋1⦌) e.edge)
        (by
          rw [← SSet.δ_naturality_apply, e.src_eq]
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (squaresOpIso C).hom_inv_id (op ⦋0⦌)) _)
        (by
          rw [← SSet.δ_naturality_apply, e.tgt_eq]
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (squaresOpIso C).hom_inv_id (op ⦋0⦌)) _)
    obtain ⟨e1, he1⟩ := opEdge_surjective (y := q) (z := q') e0
    have hq00 : (evalAtVertex (squareShapeVertex 0 0) C).app (op ⦋0⦌) q = X := by
      apply SSet.opObjEquiv.symm.injective
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (squaresOpIso_hom_comp_evalAtVertex (C := C) 1 1) (op ⦋0⦌))
        (SSet.opObjEquiv.symm q)
      have h2 := congrArg (C.op.δ 0) ha'
      rw [Edge.map_edge, ← SSet.δ_naturality_apply, e.tgt_eq, a'.tgt_eq] at h2
      exact h1.symm.trans h2
    have hq'00 : (evalAtVertex (squareShapeVertex 0 0) C).app (op ⦋0⦌) q' = X' := by
      apply SSet.opObjEquiv.symm.injective
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (squaresOpIso_hom_comp_evalAtVertex (C := C) 1 1) (op ⦋0⦌))
        (SSet.opObjEquiv.symm q')
      have h2 := congrArg (C.op.δ 1) ha'
      rw [Edge.map_edge, ← SSet.δ_naturality_apply, e.src_eq, a'.src_eq] at h2
      exact h1.symm.trans h2
    have hq11 : (evalAtVertex (squareShapeVertex 1 1) C).app (op ⦋0⦌) q = Y := by
      apply SSet.opObjEquiv.symm.injective
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (squaresOpIso_hom_comp_evalAtVertex (C := C) 0 0) (op ⦋0⦌))
        (SSet.opObjEquiv.symm q)
      have h2 := congrArg (C.op.δ 0) hb'
      rw [Edge.map_edge, ← SSet.δ_naturality_apply, e.tgt_eq, b'.tgt_eq] at h2
      exact h1.symm.trans h2
    have hq'11 : (evalAtVertex (squareShapeVertex 1 1) C).app (op ⦋0⦌) q' = Y' := by
      apply SSet.opObjEquiv.symm.injective
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (squaresOpIso_hom_comp_evalAtVertex (C := C) 0 0) (op ⦋0⦌))
        (SSet.opObjEquiv.symm q')
      have h2 := congrArg (C.op.δ 1) hb'
      rw [Edge.map_edge, ← SSet.δ_naturality_apply, e.src_eq, b'.src_eq] at h2
      exact h1.symm.trans h2
    have he1_map : (e1.map (evalAtVertex (squareShapeVertex 0 0) C)).edge =
        SSet.opObjEquiv a'.edge := by
      apply SSet.opObjEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (squaresOpIso_hom_comp_evalAtVertex (C := C) 1 1) (op ⦋1⦌)) e0.edge
      have h2 : (squaresOpIso C).hom.app (op ⦋1⦌) e0.edge = e.edge :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (squaresOpIso C).inv_hom_id (op ⦋1⦌)) e.edge
      change (SSet.opFunctor.map (evalAtVertex (squareShapeVertex (Fin.rev 1) (Fin.rev 1)) C)).app
        (op ⦋1⦌) (opEdge e1).edge = a'.edge
      rw [he1, ← h1]
      exact (congrArg ((evalAtVertex (squareShapeVertex 1 1) C.op).app (op ⦋1⦌)) h2).trans
        (by rw [← Edge.map_edge]; exact ha')
    have he1_map1 : (e1.map (evalAtVertex (squareShapeVertex 1 1) C)).edge =
        SSet.opObjEquiv b'.edge := by
      apply SSet.opObjEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (squaresOpIso_hom_comp_evalAtVertex (C := C) 0 0) (op ⦋1⦌)) e0.edge
      have h2 : (squaresOpIso C).hom.app (op ⦋1⦌) e0.edge = e.edge :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (squaresOpIso C).inv_hom_id (op ⦋1⦌)) e.edge
      change (SSet.opFunctor.map (evalAtVertex (squareShapeVertex (Fin.rev 0) (Fin.rev 0)) C)).app
        (op ⦋1⦌) (opEdge e1).edge = b'.edge
      rw [he1, ← h1]
      exact (congrArg ((evalAtVertex (squareShapeVertex 0 0) C.op).app (op ⦋1⦌)) h2).trans
        (by rw [← Edge.map_edge]; exact hb')
    let a1 : Edge X X' := Edge.mk (SSet.opObjEquiv a'.edge)
      (by simp [SSet.δ_opObjEquiv, a'.tgt_eq]) (by simp [SSet.δ_opObjEquiv, a'.src_eq])
    let b1 : Edge Y Y' := Edge.mk (SSet.opObjEquiv b'.edge)
      (by simp [SSet.δ_opObjEquiv, b'.tgt_eq]) (by simp [SSet.δ_opObjEquiv, b'.src_eq])
    refine ⟨e1, a1, b1, he1_map, he1_map1, ?_, ?_⟩
    · exact (homMk_opEdge_eq_iff (C := C)).mp (by
        convert haeq using 1; apply congrArg homMk; exact Edge.ext (Equiv.symm_apply_apply _ _))
    · exact (homMk_opEdge_eq_iff (C := C)).mp (by
        convert hbeq using 1; apply congrArg homMk; exact Edge.ext (Equiv.symm_apply_apply _ _))
  · rintro ⟨e, a', b', ha', hb', haeq, hbeq⟩
    let e' : Edge ((squaresOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm q'))
        ((squaresOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm q)) :=
      (opEdge e).map (squaresOpIso C).hom
    have h1 : (e'.map (evalAtVertex (squareShapeVertex 0 0) C.op)).edge = (opEdge b').edge := by
      have hc := ConcreteCategory.congr_hom
        (NatTrans.congr_app (squaresOpIso_hom_comp_evalAtVertex (C := C) 0 0) (op ⦋1⦌)) (opEdge e).edge
      exact hc.trans (congrArg SSet.opObjEquiv.symm hb')
    have h2 : (e'.map (evalAtVertex (squareShapeVertex 1 1) C.op)).edge = (opEdge a').edge := by
      have hc := ConcreteCategory.congr_hom
        (NatTrans.congr_app (squaresOpIso_hom_comp_evalAtVertex (C := C) 1 1) (op ⦋1⦌)) (opEdge e).edge
      exact hc.trans (congrArg SSet.opObjEquiv.symm ha')
    refine ⟨e', opEdge b', opEdge a', h1, h2, ?_, ?_⟩
    · exact (homMk_opEdge_eq_iff (C := C)).mpr hbeq
    · exact (homMk_opEdge_eq_iff (C := C)).mpr haeq

/-- Dual of `IsSuspensionSquare.existsUnique`: for a loop square `q'` and a zero square `q` in a
quasicategory `C`, every morphism between the vertices `11` extends to a map of squares with a
unique value at `00`. -/
theorem IsLoopSquare.existsUnique {C : SSet.{u}} [C.Quasicategory]
    {L X L' X' : C _⦋0⦌} {q q' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hq : IsZeroSquare L X q) (hq' : IsLoopSquare L' X' q')
    (ψ : mk X ⟶ mk X') :
    ∃! φ : mk L ⟶ mk L', HasSquareMap q q' φ ψ := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨b, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom ψ
  have hs' : IsSuspensionSquare (C := C.op) (SSet.opObjEquiv.symm X') (SSet.opObjEquiv.symm L')
      ((squaresOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm q')) :=
    isSuspensionSquare_squaresOpIso_iff.mpr hq'
  have hz : IsZeroSquare (C := C.op) (SSet.opObjEquiv.symm X) (SSet.opObjEquiv.symm L)
      ((squaresOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm q)) :=
    isZeroSquare_squaresOpIso_iff.mpr hq
  obtain ⟨θ, hθ, hθu⟩ := hs'.existsUnique hz (homMk (opEdge b))
  obtain ⟨a_op, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom θ
  obtain ⟨a, rfl⟩ := opEdge_surjective (y := L) (z := L') a_op
  refine ⟨homMk a, hasSquareMap_squaresOpIso_iff.mp hθ, fun φ hφ => ?_⟩
  obtain ⟨a', rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
  exact homMk_opEdge_eq_iff.mp (hθu _ (hasSquareMap_squaresOpIso_iff.mpr hφ))

private theorem hasSquareMap_of_homotopy {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (H : SSet.Homotopy s₁ s₂) :
    HasSquareMap (functionSpaceVertexEquiv _ C s₁) (functionSpaceVertexEquiv _ C s₂)
      (natTransComponent (natTransHom H) (squareShapeVertex 0 0))
      (natTransComponent (natTransHom H) (squareShapeVertex 1 1)) := by
  let e : Edge (functionSpaceVertexEquiv _ C s₁) (functionSpaceVertexEquiv _ C s₂) :=
    Edge.mk (SSet.yonedaEquiv (curry H.h))
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const,
          HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
        exact congrArg (functionSpaceVertexEquiv _ C) H.h₀)
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const,
          HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
        exact congrArg (functionSpaceVertexEquiv _ C) H.h₁)
  have hmap (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
      (e.map (evalAtVertex v C)).edge = (homEdge H v).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h)) ≫ evalAtVertex v C = _
    rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]
    exact (SliceClassification.homEdge_yoneda H v).symm
  exact ⟨e, homEdge H (squareShapeVertex 0 0), homEdge H (squareShapeVertex 1 1),
    hmap _, hmap _, (natTransComponent_natTransHom H _).symm,
    (natTransComponent_natTransHom H _).symm⟩

private theorem hasSquareMap_swap_both {C : SSet.{u}}
    {q q' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    {X X' S S' : C _⦋0⦌} {φ : mk X ⟶ mk X'} {ψ : mk S ⟶ mk S'}
    (h : HasSquareMap q q' φ ψ) :
    HasSquareMap (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C).app (op ⦋0⦌) q)
      (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C).app (op ⦋0⦌) q') φ ψ := by
  obtain ⟨e, a, b, ha, hb, rfl, rfl⟩ := h
  refine ⟨e.map ((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C), a, b, ?_, ?_, rfl, rfl⟩
  · have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pre_app_comp_evalAtVertex (β_ (Δ[1] : SSet.{u}) Δ[1]).hom (squareShapeVertex 0 0) C) (op ⦋1⦌))
      e.edge
    exact hc.trans ha
  · have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pre_app_comp_evalAtVertex (β_ (Δ[1] : SSet.{u}) Δ[1]).hom (squareShapeVertex 1 1) C) (op ⦋1⦌))
      e.edge
    exact hc.trans hb

private theorem swap_swap_square {C : SSet.{u}}
    (q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) :
    ((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C).app (op ⦋0⦌)
      (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C).app (op ⦋0⦌) q) = q := by
  change (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C) ≫
    ((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C)).app (op ⦋0⦌) q = q
  rw [← NatTrans.comp_app, ← pre_map, SymmetricCategory.symmetry, pre_id]
  rfl

private theorem hasSquareMap_eqToHom {C : SSet.{u}}
    {q q' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    {X₁ X₂ X₁' X₂' Y₁ Y₂ Y₁' Y₂' : C _⦋0⦌}
    {φ : mk X₁ ⟶ mk X₁'} {ψ : mk Y₁ ⟶ mk Y₁'}
    (h : HasSquareMap q q' φ ψ)
    (hX : mk X₂ = mk X₁) (hX' : mk X₁' = mk X₂')
    (hY : mk Y₂ = mk Y₁) (hY' : mk Y₁' = mk Y₂') :
    HasSquareMap q q' (eqToHom hX ≫ φ ≫ eqToHom hX') (eqToHom hY ≫ ψ ≫ eqToHom hY') := by
  obtain rfl : X₂ = X₁ := HomotopyCategory.objEquiv.symm.injective hX
  obtain rfl : X₁' = X₂' := HomotopyCategory.objEquiv.symm.injective hX'
  obtain rfl : Y₂ = Y₁ := HomotopyCategory.objEquiv.symm.injective hY
  obtain rfl : Y₁' = Y₂' := HomotopyCategory.objEquiv.symm.injective hY'
  simpa using h

/-- Helper constructing the dual double loop cube `M : smallNerve Sq2 ⟶ Fun(D, D)ᵒᵖ`, its
rotation homotopy `H : M ⟶ M_rot`, and the identifications of its faces and corners. -/
private theorem exists_doubleLoopCube_rot_homotopy {D : SSet.{u}} [D.Quasicategory]
    (hD : IsPointed D) (hlim : AdmitsFiniteLimits D)
    {t : D ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D} (ht : IsLoopSection t) :
    let Q : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]
    let E : SSet.{u} := (ihom D).obj D
    let Ω := loopFunctor t
    let σ₀ := familyToSquareVertex t
    let σ₁ := familyToSquareVertex (Ω ≫ t)
    let σ₂ := familyToSquareVertex (t ≫ (ihom Q).map Ω)
    ∃ (M : smallNerve.{u} Sq2 ⟶ E.op)
      (H : SSet.Homotopy M (smallNerveMap (orderIsoToHom rotSq2).monotone.functor ≫ M)),
      IsLoopSquare (functionSpaceVertexEquiv D D Ω) (functionSpaceVertexEquiv D D (𝟙 D)) σ₀ ∧
      IsLoopSquare (functionSpaceVertexEquiv D D (Ω ≫ Ω)) (functionSpaceVertexEquiv D D Ω) σ₁ ∧
      IsLoopSquare (functionSpaceVertexEquiv D D (Ω ≫ Ω)) (functionSpaceVertexEquiv D D Ω) σ₂ ∧
      sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨0, 0⟩).monotone.functor ≫ M =
        oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₀) ∧
      sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨0, 0⟩).monotone.functor ≫ M =
        oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₀) ∧
      sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨1, 1⟩).monotone.functor ≫ M =
        oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₁) ∧
      sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨1, 1⟩).monotone.functor ≫ M =
        oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₂) ∧
      sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨0, 0⟩).monotone.functor ≫
          (smallNerveMap (orderIsoToHom rotSq2).monotone.functor ≫ M) =
        oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₀) ∧
      sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨0, 0⟩).monotone.functor ≫
          (smallNerveMap (orderIsoToHom rotSq2).monotone.functor ≫ M) =
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₀) ∧
      sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨1, 1⟩).monotone.functor ≫
          (smallNerveMap (orderIsoToHom rotSq2).monotone.functor ≫ M) =
        oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₂) ∧
      sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨1, 1⟩).monotone.functor ≫
          (smallNerveMap (orderIsoToHom rotSq2).monotone.functor ≫ M) =
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₁) ∧
      M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Sq2))) =
        SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (𝟙 D)) ∧
      M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨0, 0⟩⟩ : Sq2))) =
        SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D Ω) ∧
      M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨1, 1⟩⟩ : Sq2))) =
        SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D Ω) ∧
      M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨1, 1⟩⟩ : Sq2))) =
        SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (Ω ≫ Ω)) ∧
      natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Sq2))) =
        eqToHom (congrArg (fun v => mk (M.app (op ⦋0⦌) v)) (nerveVertex_rotSq2_eq _ rfl).symm) ∧
      natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨1, 1⟩⟩ : Sq2))) =
        eqToHom (congrArg (fun v => mk (M.app (op ⦋0⦌) v)) (nerveVertex_rotSq2_eq _ rfl).symm) := by
  intro Q E Ω σ₀ σ₁ σ₂
  have : E.Quasicategory := functorSimplicialSet_quasicategory D D
  have : E.op.Quasicategory := quasicategory_op
  have hpD : AdmitsPullbacks D := fun p =>
    (HigherToposTheory.LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram D).mp
      hlim (Λ[2, 2] : SSet.{u}) p
  have hΩ_zero : ∀ z : D _⦋0⦌, IsZero D z → IsZero D (Ω.app (op ⦋0⦌) z) := by
    intro z hz
    have hfin : IsFinal D (Ω.app (op ⦋0⦌) z) := by
      let c_z : simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ D := SSet.const z
      have hlim_z : IsLimitDiagram c_z :=
        (isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u})) c_z).mpr (by
          rw [SSet.comp_const, SSet.yonedaEquiv_const]; exact hz.2)
      have hlim_Ω := ht.isLimitDiagram_comp hD hpD c_z hlim_z
      simpa only [c_z, SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const] using
        (isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u})) (c_z ≫ Ω)).mp hlim_Ω
    obtain ⟨o, ho⟩ := hD
    obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr hfin).isTerminal_homotopyCategory
    obtain ⟨t₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr ho.2).isTerminal_homotopyCategory
    exact isZero_of_nonempty_iso ho ⟨t₂.uniqueUpToIso t₁⟩
  -- Pointedness and finite colimits in `E.op`.
  have hE_pt : IsPointed E := by
    obtain ⟨z, hz⟩ := hD
    exact ⟨_, HigherAlgebra.Stable.isZero_functionSpaceVertexEquiv_const D hz⟩
  have hEop_pt : IsPointed E.op := by
    obtain ⟨z, hz⟩ := hE_pt
    exact ⟨_, (isZero_op_iff z).mpr hz⟩
  have hEop_colim : AdmitsFiniteColimits E.op := by
    obtain ⟨z, hz⟩ := hEop_pt
    have hE_pb : AdmitsPullbacks E := fun p => by
      obtain ⟨c, hc₁, hc₂, -⟩ := exists_pointwiseLimitDiagram p fun _ => hpD _
      exact ⟨c, hc₁, hc₂⟩
    exact (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts E.op).2
      ⟨⟨z, hz.1⟩, admitsPushouts_op_of_admitsPullbacks hE_pb⟩
  -- Double loop cube `N : Q ⊗ Q ⟶ E` given by `(a, b) ↦ (d ↦ t(t(d)(b))(a))`.
  let N : Q ⊗ Q ⟶ E :=
    curry ((β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom ≫ (Q ◁ uncurry t) ≫ uncurry t)
  -- Dualize `N` to `M : smallNerve Sq2 ⟶ E.op`.
  let shOp : Q ≅ Q.op := β_ (Δ[1] : SSet.{u}) Δ[1] ≪≫ squareOpIso.symm
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have : PreservesLimits SSet.opFunctor.{u} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let N_op : Q ⊗ Q ⟶ E.op :=
    (shOp.hom ⊗ₘ shOp.hom) ≫ inv (CartesianMonoidalCategory.prodComparison SSet.opFunctor Q Q) ≫
      SSet.opFunctor.map N
  let M : smallNerve.{u} Sq2 ⟶ E.op := sq2IsoSmall.{u}.inv ≫ N_op
  have hshOp_app (i j : Fin 2) :
      shOp.hom.app (op ⦋0⦌) (squareShapeVertex i j) =
        SSet.opObjEquiv.symm (squareShapeVertex j.rev i.rev) := by
    fin_cases i <;> fin_cases j <;> rfl
  -- Evaluate `N` on a vertex.
  have hN_val (a₁ a₂ b₁ b₂ : Fin 2) :
      N.app (op ⦋0⦌) ((squareShapeVertex a₁ a₂, squareShapeVertex b₁ b₂) : (Q ⊗ Q) _⦋0⦌) =
        functionSpaceVertexEquiv D D (t ≫ evalAtVertex (squareShapeVertex b₁ b₂) D ≫
          t ≫ evalAtVertex (squareShapeVertex a₁ a₂) D) := by
    let p₀ : (Q ⊗ Q) _⦋0⦌ := (squareShapeVertex a₁ a₂, squareShapeVertex b₁ b₂)
    apply (functionSpaceVertexEquiv D D).symm.injective
    rw [Equiv.symm_apply_apply]
    change (D.functionSpaceVertexEquiv D).symm (N.app (op ⦋0⦌) p₀) = _
    rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app]
    dsimp only [N]
    rw [uncurry_curry]
    have hlift : lift (𝟙 D) (SSet.const p₀) ≫
        (β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom =
        lift (SSet.const (squareShapeVertex a₁ a₂))
          (lift (SSet.const (squareShapeVertex b₁ b₂)) (𝟙 D)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.associator_hom_fst,
          CartesianMonoidalCategory.braiding_hom_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
          p₀]; rfl
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.associator_hom_snd_fst,
            CartesianMonoidalCategory.braiding_hom_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
            p₀]; rfl
        · simp only [Category.assoc, CartesianMonoidalCategory.associator_hom_snd_snd,
            CartesianMonoidalCategory.braiding_hom_snd, CartesianMonoidalCategory.lift_fst]
          rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    have hwl : lift (SSet.const (squareShapeVertex a₁ a₂))
        (lift (SSet.const (squareShapeVertex b₁ b₂)) (𝟙 D)) ≫ (Q ◁ uncurry t) =
        lift (SSet.const (squareShapeVertex a₁ a₂))
          (lift (SSet.const (squareShapeVertex b₁ b₂)) (𝟙 D) ≫ uncurry t) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    have hfac : lift (SSet.const (squareShapeVertex a₁ a₂))
        (t ≫ evalAtVertex (squareShapeVertex b₁ b₂) D) =
        (t ≫ evalAtVertex (squareShapeVertex b₁ b₂) D) ≫
          lift (SSet.const (squareShapeVertex a₁ a₂)) (𝟙 D) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    calc lift (𝟙 D) (SSet.const p₀) ≫ (β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom ≫
          (Q ◁ uncurry t) ≫ uncurry t
        = (lift (𝟙 D) (SSet.const p₀) ≫ (β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom) ≫
          (Q ◁ uncurry t) ≫ uncurry t := by simp only [Category.assoc]
      _ = (lift (SSet.const (squareShapeVertex a₁ a₂))
            (lift (SSet.const (squareShapeVertex b₁ b₂)) (𝟙 D)) ≫ (Q ◁ uncurry t)) ≫ uncurry t := by
            rw [hlift, Category.assoc]
      _ = lift (SSet.const (squareShapeVertex a₁ a₂))
            (t ≫ evalAtVertex (squareShapeVertex b₁ b₂) D) ≫ uncurry t := by
            rw [hwl, ← comp_evalAtVertex]
      _ = t ≫ evalAtVertex (squareShapeVertex b₁ b₂) D ≫ t ≫
            evalAtVertex (squareShapeVertex a₁ a₂) D := by
            rw [hfac, Category.assoc, ← comp_evalAtVertex, Category.assoc]
  -- Evaluate `N` on the 4 faces.
  have hN_fixSnd (v : Q _⦋0⦌) :
      lift (𝟙 Q) (SSet.const v) ≫ N =
        (functionSpaceVertexEquiv Q E).symm
          (familyToSquareVertex ((t ≫ evalAtVertex v D) ≫ t)) := by
    dsimp only [familyToSquareVertex]
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, uncurry_natural_left]
    have h1 : (D ◁ lift (𝟙 Q) (SSet.const v)) ≫ (β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom =
        (β_ D Q).hom ≫ (Q ◁ lift (SSet.const v) (𝟙 D)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    calc (D ◁ lift (𝟙 Q) (SSet.const v)) ≫ ((β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom ≫
          (Q ◁ uncurry t) ≫ uncurry t)
        = ((D ◁ lift (𝟙 Q) (SSet.const v)) ≫ (β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom) ≫
          (Q ◁ uncurry t) ≫ uncurry t := by simp only [Category.assoc]
      _ = (β_ D Q).hom ≫ ((Q ◁ lift (SSet.const v) (𝟙 D)) ≫ (Q ◁ uncurry t)) ≫ uncurry t := by
            rw [h1]; simp only [Category.assoc]
      _ = (β_ D Q).hom ≫ (Q ◁ (t ≫ evalAtVertex v D)) ≫ uncurry t := by
            rw [← whiskerLeft_comp, comp_evalAtVertex]
  have hN_fixFst (v : Q _⦋0⦌) :
      lift (SSet.const v) (𝟙 Q) ≫ N =
        (functionSpaceVertexEquiv Q E).symm
          (familyToSquareVertex (t ≫ (ihom Q).map (t ≫ evalAtVertex v D))) := by
    dsimp only [familyToSquareVertex]
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, uncurry_natural_right]
    have h1 : (D ◁ lift (SSet.const v) (𝟙 Q)) ≫ (β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom ≫
        (Q ◁ uncurry t) = lift (SSet.const v) ((β_ D Q).hom ≫ uncurry t) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · have haux : (D ◁ lift (SSet.const v) (𝟙 Q)) ≫ (β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom ≫
            snd Q (Q ⊗ D) = (β_ D Q).hom := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        calc (D ◁ lift (SSet.const v) (𝟙 Q)) ≫ (β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom ≫
              (Q ◁ uncurry t) ≫ snd Q D
            = ((D ◁ lift (SSet.const v) (𝟙 Q)) ≫ (β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom ≫
                snd Q (Q ⊗ D)) ≫ uncurry t := by
                simp only [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
          _ = lift (SSet.const v) ((β_ D Q).hom ≫ uncurry t) ≫ snd Q D := by
                rw [haux, CartesianMonoidalCategory.lift_snd]
    calc (D ◁ lift (SSet.const v) (𝟙 Q)) ≫ (β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom ≫
          (Q ◁ uncurry t) ≫ uncurry t
        = ((D ◁ lift (SSet.const v) (𝟙 Q)) ≫ (β_ D (Q ⊗ Q)).hom ≫ (α_ Q Q D).hom ≫
            (Q ◁ uncurry t)) ≫ uncurry t := by simp only [Category.assoc]
      _ = lift (SSet.const v) ((β_ D Q).hom ≫ uncurry t) ≫ uncurry t := by rw [h1]
      _ = (β_ D Q).hom ≫ uncurry t ≫ t ≫ evalAtVertex v D := by
            have h2 : lift (SSet.const v) ((β_ D Q).hom ≫ uncurry t) =
                ((β_ D Q).hom ≫ uncurry t) ≫ lift (SSet.const v) (𝟙 D) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
            rw [h2, Category.assoc, comp_evalAtVertex, Category.assoc]
  -- Evaluate `M` on vertices and faces.
  have hM_val (a₁ a₂ b₁ b₂ : Fin 2) :
      M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ : Sq2))) =
        SSet.opObjEquiv.symm (N.app (op ⦋0⦌)
          ((squareShapeVertex a₂.rev a₁.rev, squareShapeVertex b₂.rev b₁.rev) : (Q ⊗ Q) _⦋0⦌)) := by
    let p₀ : (Q ⊗ Q) _⦋0⦌ := (squareShapeVertex a₁ a₂, squareShapeVertex b₁ b₂)
    let p₀' : (Q ⊗ Q) _⦋0⦌ := (squareShapeVertex a₂.rev a₁.rev, squareShapeVertex b₂.rev b₁.rev)
    have hsq : nerveVertex (AsSmall.up.obj (⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ : Sq2)) =
        sq2IsoSmall.{u}.hom.app (op ⦋0⦌) p₀ :=
      (sq2IsoSmall_hom_app a₁ a₂ b₁ b₂).symm
    rw [hsq]
    change (sq2IsoSmall.{u}.hom ≫ sq2IsoSmall.{u}.inv ≫ N_op).app (op ⦋0⦌) p₀ = _
    rw [Iso.hom_inv_id_assoc]
    have hpc : (SSet.const p₀ : (Δ[0] : SSet.{u}) ⟶ Q ⊗ Q) ≫
        (shOp.hom ⊗ₘ shOp.hom) ≫ inv (CartesianMonoidalCategory.prodComparison SSet.opFunctor Q Q) =
        SSet.const (SSet.opObjEquiv.symm p₀') := by
      rw [← Category.assoc, IsIso.comp_inv_eq]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc (SSet.const (SSet.opObjEquiv.symm p₀')),
          CartesianMonoidalCategory.prodComparison_fst, Category.assoc (SSet.const p₀),
          CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc (SSet.const p₀),
          SSet.const_comp, SSet.const_comp]
        change SSet.const (shOp.hom.app (op ⦋0⦌) (squareShapeVertex a₁ a₂)) = _
        rw [hshOp_app]
        exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
      · rw [Category.assoc (SSet.const (SSet.opObjEquiv.symm p₀')),
          CartesianMonoidalCategory.prodComparison_snd, Category.assoc (SSet.const p₀),
          CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc (SSet.const p₀),
          SSet.const_comp, SSet.const_comp]
        change SSet.const (shOp.hom.app (op ⦋0⦌) (squareShapeVertex b₁ b₂)) = _
        rw [hshOp_app]
        exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
    have h1 : (SSet.const p₀ : (Δ[0] : SSet.{u}) ⟶ Q ⊗ Q) ≫ N_op =
        SSet.const (SSet.opObjEquiv.symm (N.app (op ⦋0⦌) p₀')) := by
      dsimp only [N_op]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (SSet.const p₀), hpc, SSet.const_comp]
      rfl
    rw [SSet.const_comp] at h1
    exact (SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv h1).trans (SSet.yonedaEquiv_const _))
  have hM_fixSnd (b₁ b₂ : Fin 2) :
      sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨b₁, b₂⟩).monotone.functor ≫ M =
        oppositeSquare (lift (𝟙 Q) (SSet.const (squareShapeVertex b₂.rev b₁.rev)) ≫ N) := by
    have hfac : sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨b₁, b₂⟩).monotone.functor ≫
        sq2IsoSmall.{u}.inv = lift (𝟙 Q) (SSet.const (squareShapeVertex b₁ b₂)) := by
      apply sq2_hom_ext
      intro v
      obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
      obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
      have hv : v = squareShapeVertex i j := Prod.ext hi.symm hj.symm
      rw [hv]
      apply (ConcreteCategory.bijective_of_isIso (sq2IsoSmall.{u}.hom.app (op ⦋0⦌))).1
      change (sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨b₁, b₂⟩).monotone.functor ≫
        sq2IsoSmall.{u}.inv ≫ sq2IsoSmall.{u}.hom).app (op ⦋0⦌) (squareShapeVertex i j) = _
      rw [Iso.inv_hom_id, Category.comp_id, NatTrans.comp_app, ConcreteCategory.comp_apply,
        sqIsoSmall_hom_app]
      exact (ComposableArrows.ext₀ rfl).trans (sq2IsoSmall_hom_app i j b₁ b₂).symm
    dsimp only [M]
    rw [← Category.assoc _ sq2IsoSmall.{u}.inv, ← Category.assoc sqIsoSmall.{u}.hom, hfac]
    dsimp only [N_op, oppositeSquare]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Functor.map_comp, ← Category.assoc]
    refine congrArg (· ≫ SSet.opFunctor.map N) ?_
    rw [IsIso.comp_inv_eq]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
        CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.id_comp, Category.assoc,
        ← Functor.map_comp, CartesianMonoidalCategory.lift_fst,
        CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
        CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc,
        CartesianMonoidalCategory.lift_snd, Category.assoc, ← Functor.map_comp,
        CartesianMonoidalCategory.lift_snd, SSet.const_comp, hshOp_app]
      exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  have hM_fixFst (a₁ a₂ : Fin 2) :
      sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨a₁, a₂⟩).monotone.functor ≫ M =
        oppositeSquare (lift (SSet.const (squareShapeVertex a₂.rev a₁.rev)) (𝟙 Q) ≫ N) := by
    have hfac : sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨a₁, a₂⟩).monotone.functor ≫
        sq2IsoSmall.{u}.inv = lift (SSet.const (squareShapeVertex a₁ a₂)) (𝟙 Q) := by
      apply sq2_hom_ext
      intro v
      obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
      obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
      have hv : v = squareShapeVertex i j := Prod.ext hi.symm hj.symm
      rw [hv]
      apply (ConcreteCategory.bijective_of_isIso (sq2IsoSmall.{u}.hom.app (op ⦋0⦌))).1
      change (sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨a₁, a₂⟩).monotone.functor ≫
        sq2IsoSmall.{u}.inv ≫ sq2IsoSmall.{u}.hom).app (op ⦋0⦌) (squareShapeVertex i j) = _
      rw [Iso.inv_hom_id, Category.comp_id, NatTrans.comp_app, ConcreteCategory.comp_apply,
        sqIsoSmall_hom_app]
      exact (ComposableArrows.ext₀ rfl).trans (sq2IsoSmall_hom_app a₁ a₂ i j).symm
    dsimp only [M]
    rw [← Category.assoc _ sq2IsoSmall.{u}.inv, ← Category.assoc sqIsoSmall.{u}.hom, hfac]
    dsimp only [N_op, oppositeSquare]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Functor.map_comp, ← Category.assoc]
    refine congrArg (· ≫ SSet.opFunctor.map N) ?_
    rw [IsIso.comp_inv_eq]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
        CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.assoc, ← Functor.map_comp,
        CartesianMonoidalCategory.lift_fst, SSet.const_comp, hshOp_app]
      exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
        CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc,
        CartesianMonoidalCategory.lift_snd, Category.id_comp, Category.assoc,
        ← Functor.map_comp, CartesianMonoidalCategory.lift_snd,
        CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
  -- Verify `σ₀`, `σ₁`, `σ₂` are loop squares in `E`.
  have hσ₀_loop : IsLoopSquare (functionSpaceVertexEquiv D D Ω) (functionSpaceVertexEquiv D D (𝟙 D)) σ₀ := by
    have h := isLoopSquare_familyToSquareVertex hpD t fun d => by
      have hd := ht.isLoopSquare d
      rw [ht.comp_evalAtVertex_one_one]
      exact hd
    rwa [ht.comp_evalAtVertex_one_one] at h
  have hσ₁_loop : IsLoopSquare (functionSpaceVertexEquiv D D (Ω ≫ Ω)) (functionSpaceVertexEquiv D D Ω) σ₁ := by
    have h := isLoopSquare_familyToSquareVertex hpD (Ω ≫ t) fun d => by
      have hd := ht.isLoopSquare (Ω.app (op ⦋0⦌) d)
      rw [Category.assoc Ω t (evalAtVertex (squareShapeVertex 1 1) D),
        ht.comp_evalAtVertex_one_one, Category.comp_id]
      exact hd
    rw [Category.assoc Ω t (evalAtVertex (squareShapeVertex 1 1) D),
      ht.comp_evalAtVertex_one_one, Category.comp_id] at h
    exact h
  have hσ₂_loop : IsLoopSquare (functionSpaceVertexEquiv D D (Ω ≫ Ω)) (functionSpaceVertexEquiv D D Ω) σ₂ := by
    have h := isLoopSquare_familyToSquareVertex hpD (t ≫ (ihom Q).map Ω) fun d => by
      have hd := ht.isLoopSquare d
      refine ⟨⟨by rw [Category.assoc, ihom_map_comp_evalAtVertex]; rfl,
        by rw [Category.assoc, ihom_map_comp_evalAtVertex]; rfl,
        by rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc,
            ihom_map_comp_evalAtVertex]; exact hΩ_zero _ hd.one_zero,
        by rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc,
            ihom_map_comp_evalAtVertex]; exact hΩ_zero _ hd.zero_one⟩, ?_⟩
      have hpb : (functionSpaceVertexEquiv Q D).symm ((t ≫ (ihom Q).map Ω).app (op ⦋0⦌) d) =
          (functionSpaceVertexEquiv Q D).symm (t.app (op ⦋0⦌) d) ≫ Ω := by
        apply (functionSpaceVertexEquiv Q D).injective
        rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
        rfl
      rw [hpb, IsPullbackSquare, ← Category.assoc]
      exact ht.isLimitDiagram_comp hD hpD _ hd.isPullbackSquare
    rw [Category.assoc t ((ihom Q).map Ω), ihom_map_comp_evalAtVertex, ← Category.assoc t,
      Category.assoc t ((ihom Q).map Ω), ihom_map_comp_evalAtVertex, ← Category.assoc t,
      ht.comp_evalAtVertex_one_one, Category.id_comp] at h
    exact h
  -- Identify the 4 faces of `M` as `oppositeSquare` of `σ₀, σ₀, σ₁, σ₂`.
  have hM_s0_row : sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨0, 0⟩).monotone.functor ≫ M =
      oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₀) := by
    rw [hM_fixSnd, hN_fixSnd, show squareShapeVertex (0 : Fin 2).rev (0 : Fin 2).rev = squareShapeVertex 1 1 from rfl,
      ht.comp_evalAtVertex_one_one, Category.id_comp]
  have hM_s0_col : sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨0, 0⟩).monotone.functor ≫ M =
      oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₀) := by
    rw [hM_fixFst, hN_fixFst, show squareShapeVertex (0 : Fin 2).rev (0 : Fin 2).rev = squareShapeVertex 1 1 from rfl,
      ht.comp_evalAtVertex_one_one, CategoryTheory.Functor.map_id, Category.comp_id]
  have hM_s1 : sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨1, 1⟩).monotone.functor ≫ M =
      oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₁) := by
    rw [hM_fixSnd, hN_fixSnd, show squareShapeVertex (1 : Fin 2).rev (1 : Fin 2).rev = squareShapeVertex 0 0 from rfl]
    rfl
  have hM_s2 : sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨1, 1⟩).monotone.functor ≫ M =
      oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₂) := by
    rw [hM_fixFst, hN_fixFst, show squareShapeVertex (1 : Fin 2).rev (1 : Fin 2).rev = squareShapeVertex 0 0 from rfl]
    rfl
  -- Apply `doubleSuspensionCube_rot_id` to `M`.
  have hM_zero : ∀ p : Sq2, (p.1 = ⟨1, 0⟩ ∨ p.1 = ⟨0, 1⟩ ∨ p.2 = ⟨1, 0⟩ ∨ p.2 = ⟨0, 1⟩) →
      IsZero E.op (M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj p))) := by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hp
    rw [hM_val, isZero_op_iff, hN_val]
    have hpt_zero (f : D ⟶ D) (hf : ∀ d : D _⦋0⦌, IsZero D (f.app (op ⦋0⦌) d)) :
        IsZero E (functionSpaceVertexEquiv D D f) := by
      refine ⟨(isInitial_iff_isColimitDiagram_empty _).mpr ?_,
        SliceClassification.isFinal_functor_of_pointwise fun d => by
          rw [evalAtVertex_app_functionSpaceVertexEquiv]; exact (hf d).2⟩
      have hcol (d : D _⦋0⦌) : IsColimitDiagram
          (((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
            SSet.const (functionSpaceVertexEquiv D D f)) ≫ evalAtVertex d D) := by
        rw [Category.assoc, SSet.const_comp, evalAtVertex_app_functionSpaceVertexEquiv]
        exact (isInitial_iff_isColimitDiagram_empty _).mp (hf d).1
      exact (isColimitDiagram_functorSimplicialSet_iff _
        fun d => ⟨_, (Category.assoc _ _ _).symm, hcol d⟩).mpr hcol
    have hrev0 : (0 : Fin 2).rev = 1 := rfl
    have hrev1 : (1 : Fin 2).rev = 0 := rfl
    refine hpt_zero _ fun d => ?_
    rcases hp with h | h | h | h
    · cases h; simp only [hrev0, hrev1]; exact (ht.isLoopSquare _).one_zero
    · cases h; simp only [hrev0, hrev1]; exact (ht.isLoopSquare _).zero_one
    · cases h
      have hzd : IsZero D ((t ≫ evalAtVertex (squareShapeVertex 1 0) D).app (op ⦋0⦌) d) :=
        (ht.isLoopSquare d).one_zero
      fin_cases a₁ <;> fin_cases a₂
      · simp only [Fin.zero_eta, hrev0, hrev1]
        rw [ht.comp_evalAtVertex_one_one, Category.comp_id]
        exact hzd
      · simp only [Fin.zero_eta, Fin.mk_one, hrev0, hrev1]; exact (ht.isLoopSquare _).zero_one
      · simp only [Fin.zero_eta, Fin.mk_one, hrev0, hrev1]; exact (ht.isLoopSquare _).one_zero
      · simp only [Fin.mk_one, hrev0, hrev1]; exact hΩ_zero _ hzd
    · cases h
      have hzd : IsZero D ((t ≫ evalAtVertex (squareShapeVertex 0 1) D).app (op ⦋0⦌) d) :=
        (ht.isLoopSquare d).zero_one
      fin_cases a₁ <;> fin_cases a₂
      · simp only [Fin.zero_eta, hrev0, hrev1]
        rw [ht.comp_evalAtVertex_one_one, Category.comp_id]
        exact hzd
      · simp only [Fin.zero_eta, Fin.mk_one, hrev0, hrev1]; exact (ht.isLoopSquare _).zero_one
      · simp only [Fin.zero_eta, Fin.mk_one, hrev0, hrev1]; exact (ht.isLoopSquare _).one_zero
      · simp only [Fin.mk_one, hrev0, hrev1]; exact hΩ_zero _ hzd
  obtain ⟨H, hH₀₀, hH₁₁⟩ := doubleSuspensionCube_rot_id hEop_pt hEop_colim M hM_zero
    (hM_s0_col.symm ▸ (isPushoutSquare_oppositeSquare_iff _).mpr hσ₀_loop.isPullbackSquare)
    (hM_s0_row.symm ▸ (isPushoutSquare_oppositeSquare_iff _).mpr hσ₀_loop.isPullbackSquare)
    (hM_s2.symm ▸ (isPushoutSquare_oppositeSquare_iff _).mpr hσ₂_loop.isPullbackSquare)
  -- Identify the 4 faces of `M_rot = smallNerveMap rotSq2 ≫ M`.
  let M_rot := smallNerveMap (orderIsoToHom rotSq2).monotone.functor ≫ M
  let sw : Sq →o Sq := { toFun := fun p => ⟨p.2, p.1⟩, monotone' := fun _ _ h => ⟨h.2, h.1⟩ }
  have hswap_sq : sqIsoSmall.{u}.hom ≫ smallNerveMap sw.monotone.functor ≫ sqIsoSmall.{u}.inv =
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
    apply (cancel_mono sqIsoSmall.{u}.hom).mp
    apply smallNerve_hom_ext
    intro v
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
    obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
    have hv : v = squareShapeVertex i j := Prod.ext hi.symm hj.symm
    rw [hv]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, NatTrans.comp_app,
      ConcreteCategory.comp_apply, sqIsoSmall_hom_app]
    exact (ComposableArrows.ext₀ rfl).trans (sqIsoSmall_hom_app j i).symm
  have hsw' : sqIsoSmall.{u}.hom ≫ smallNerveMap sw.monotone.functor =
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ sqIsoSmall.{u}.hom := by
    rw [← hswap_sq, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hMrot_s0_row : sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨0, 0⟩).monotone.functor ≫ M_rot =
      oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₀) := by
    have hcomp : smallNerveMap.{u} (fixSnd ⟨0, 0⟩).monotone.functor ≫
        smallNerveMap (orderIsoToHom rotSq2).monotone.functor =
        smallNerveMap (fixFst ⟨0, 0⟩).monotone.functor := by
      apply smallNerve_hom_ext; intro v; obtain ⟨⟨p⟩, rfl⟩ := nerveVertex_surjective v
      exact ComposableArrows.ext₀ rfl
    dsimp only [M_rot]
    rw [← Category.assoc (smallNerveMap (fixSnd ⟨0, 0⟩).monotone.functor), hcomp]
    exact hM_s0_col
  have hMrot_s0_col : sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨0, 0⟩).monotone.functor ≫ M_rot =
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₀) := by
    have hcomp : smallNerveMap.{u} (fixFst ⟨0, 0⟩).monotone.functor ≫
        smallNerveMap (orderIsoToHom rotSq2).monotone.functor =
        smallNerveMap sw.monotone.functor ≫ smallNerveMap (fixSnd ⟨0, 0⟩).monotone.functor := by
      apply smallNerve_hom_ext; intro v; obtain ⟨⟨p⟩, rfl⟩ := nerveVertex_surjective v
      exact ComposableArrows.ext₀ rfl
    dsimp only [M_rot]
    rw [← Category.assoc (smallNerveMap (fixFst ⟨0, 0⟩).monotone.functor), hcomp,
      Category.assoc, ← Category.assoc sqIsoSmall.{u}.hom, hsw', Category.assoc, hM_s0_row]
  have hMrot_s2 : sqIsoSmall.{u}.hom ≫ smallNerveMap (fixSnd ⟨1, 1⟩).monotone.functor ≫ M_rot =
      oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₂) := by
    have hcomp : smallNerveMap.{u} (fixSnd ⟨1, 1⟩).monotone.functor ≫
        smallNerveMap (orderIsoToHom rotSq2).monotone.functor =
        smallNerveMap (fixFst ⟨1, 1⟩).monotone.functor := by
      apply smallNerve_hom_ext; intro v; obtain ⟨⟨p⟩, rfl⟩ := nerveVertex_surjective v
      exact ComposableArrows.ext₀ rfl
    dsimp only [M_rot]
    rw [← Category.assoc (smallNerveMap (fixSnd ⟨1, 1⟩).monotone.functor), hcomp]
    exact hM_s2
  have hMrot_s1_swap : sqIsoSmall.{u}.hom ≫ smallNerveMap (fixFst ⟨1, 1⟩).monotone.functor ≫ M_rot =
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ oppositeSquare ((functionSpaceVertexEquiv Q E).symm σ₁) := by
    have hcomp : smallNerveMap.{u} (fixFst ⟨1, 1⟩).monotone.functor ≫
        smallNerveMap (orderIsoToHom rotSq2).monotone.functor =
        smallNerveMap sw.monotone.functor ≫ smallNerveMap (fixSnd ⟨1, 1⟩).monotone.functor := by
      apply smallNerve_hom_ext; intro v; obtain ⟨⟨p⟩, rfl⟩ := nerveVertex_surjective v
      exact ComposableArrows.ext₀ rfl
    dsimp only [M_rot]
    rw [← Category.assoc (smallNerveMap (fixFst ⟨1, 1⟩).monotone.functor), hcomp,
      Category.assoc, ← Category.assoc sqIsoSmall.{u}.hom, hsw', Category.assoc, hM_s1]
  -- Helper: compute the 4 corners of `M` explicitly.
  have hM00 : M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Sq2))) =
      SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (𝟙 D)) := by
    rw [hM_val, hN_val]
    congr 2
    change t ≫ evalAtVertex (squareShapeVertex 1 1) D ≫ t ≫ evalAtVertex (squareShapeVertex 1 1) D = 𝟙 D
    rw [ht.comp_evalAtVertex_one_one, Category.comp_id, ht.comp_evalAtVertex_one_one]
  have hM10 : M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨0, 0⟩⟩ : Sq2))) =
      SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D Ω) := by
    rw [hM_val, hN_val]
    congr 2
    change t ≫ evalAtVertex (squareShapeVertex 1 1) D ≫ t ≫ evalAtVertex (squareShapeVertex 0 0) D = Ω
    rw [← Category.assoc, ht.comp_evalAtVertex_one_one, Category.id_comp]; rfl
  have hM01 : M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨1, 1⟩⟩ : Sq2))) =
      SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D Ω) := by
    rw [hM_val, hN_val]
    congr 2
    change t ≫ evalAtVertex (squareShapeVertex 0 0) D ≫ t ≫ evalAtVertex (squareShapeVertex 1 1) D = Ω
    rw [ht.comp_evalAtVertex_one_one, Category.comp_id]; rfl
  have hM11 : M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨1, 1⟩⟩ : Sq2))) =
      SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (Ω ≫ Ω)) := by
    rw [hM_val, hN_val]
    congr 2
  exact ⟨M, H, hσ₀_loop, hσ₁_loop, hσ₂_loop, hM_s0_row, hM_s0_col, hM_s1, hM_s2,
    hMrot_s0_row, hMrot_s0_col, hMrot_s2, hMrot_s1_swap, hM00, hM10, hM01, hM11, hH₀₀, hH₁₁⟩

/-- Symmetry of double loops: for any loop section `t` with loop functor `Ω = loopFunctor t` on a
pointed quasicategory `D` admitting finite limits, the comparison automorphism
`swap : Ω ≫ Ω ⟶ Ω ≫ Ω` between the two double loop squares `t ≫ (ihom Q).map Ω` and `Ω ≫ t`
equals both post-whiskering `Ω(inv)` and pre-whiskering `inv(Ω)` of the inversion involution
`inv : Ω ⟶ Ω`, and both are involutions. -/
private theorem hasSquareMap_map_cast {C C' : SSet.{u}}
    (F : C ⟶ C') {q₁ q₂ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    {r₁ r₂ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C') _⦋0⦌}
    {X₁ X₂ Y₁ Y₂ : C _⦋0⦌} {X₁' X₂' Y₁' Y₂' : C' _⦋0⦌}
    {φ : mk X₁ ⟶ mk X₂} {ψ : mk Y₁ ⟶ mk Y₂}
    (h : HasSquareMap q₁ q₂ φ ψ)
    (hr₁ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F).app (op ⦋0⦌) q₁ = r₁)
    (hr₂ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F).app (op ⦋0⦌) q₂ = r₂)
    (hX₁ : mk X₁' = (mapHomotopyCategory F).obj (mk X₁))
    (hX₂ : (mapHomotopyCategory F).obj (mk X₂) = mk X₂')
    (hY₁ : mk Y₁' = (mapHomotopyCategory F).obj (mk Y₁))
    (hY₂ : (mapHomotopyCategory F).obj (mk Y₂) = mk Y₂') :
    HasSquareMap r₁ r₂
      (eqToHom hX₁ ≫ (mapHomotopyCategory F).map φ ≫ eqToHom hX₂)
      (eqToHom hY₁ ≫ (mapHomotopyCategory F).map ψ ≫ eqToHom hY₂) := by
  subst hr₁ hr₂
  have hx1 : X₁' = F.app (op ⦋0⦌) X₁ := HomotopyCategory.objEquiv.symm.injective hX₁
  have hx2 : F.app (op ⦋0⦌) X₂ = X₂' := HomotopyCategory.objEquiv.symm.injective hX₂
  have hy1 : Y₁' = F.app (op ⦋0⦌) Y₁ := HomotopyCategory.objEquiv.symm.injective hY₁
  have hy2 : F.app (op ⦋0⦌) Y₂ = Y₂' := HomotopyCategory.objEquiv.symm.injective hY₂
  subst hx1 hx2 hy1 hy2
  have hφ : (eqToHom hX₁ ≫ (mapHomotopyCategory F).map φ ≫ eqToHom hX₂ :
      (mapHomotopyCategory F).obj (mk X₁) ⟶ (mapHomotopyCategory F).obj (mk X₂)) =
      (mapHomotopyCategory F).map φ := by
    change 𝟙 _ ≫ (mapHomotopyCategory F).map φ ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  have hψ : (eqToHom hY₁ ≫ (mapHomotopyCategory F).map ψ ≫ eqToHom hY₂ :
      (mapHomotopyCategory F).obj (mk Y₁) ⟶ (mapHomotopyCategory F).obj (mk Y₂)) =
      (mapHomotopyCategory F).map ψ := by
    change 𝟙 _ ≫ (mapHomotopyCategory F).map ψ ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  change HasSquareMap _ _
    (eqToHom hX₁ ≫ (mapHomotopyCategory F).map φ ≫ eqToHom hX₂ :
      (mapHomotopyCategory F).obj (mk X₁) ⟶ (mapHomotopyCategory F).obj (mk X₂))
    (eqToHom hY₁ ≫ (mapHomotopyCategory F).map ψ ≫ eqToHom hY₂ :
      (mapHomotopyCategory F).obj (mk Y₁) ⟶ (mapHomotopyCategory F).obj (mk Y₂))
  rw [hφ, hψ]
  exact h.map F

private theorem hasSquareMap_pre_inv {D : SSet.{u}}
    (g : D ⟶ D) (t : D ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D)
    {a b : D ⟶ D} {φ : functorHomotopyObj a ⟶ functorHomotopyObj b}
    (hinv_sq : HasSquareMap
      (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app ((ihom D).obj D)).app (op ⦋0⦌) (familyToSquareVertex t))
      (familyToSquareVertex t) φ (𝟙 (functorHomotopyObj (𝟙 D)))) :
    HasSquareMap
      (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app ((ihom D).obj D)).app (op ⦋0⦌)
        (familyToSquareVertex (g ≫ t)))
      (familyToSquareVertex (g ≫ t))
      (natTransWhiskerLeft g rfl rfl φ)
      (𝟙 (functorHomotopyObj g)) := by
  have h1 : HasSquareMap (familyToSquareVertex (t ≫ (pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app D))
      (familyToSquareVertex t) φ (𝟙 (functorHomotopyObj (𝟙 D))) := by
    rw [← familyToSquareVertex_swap t]; exact hinv_sq
  have hsrc : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map ((pre g).app D)).app (op ⦋0⦌)
      (familyToSquareVertex (t ≫ (pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app D)) =
      ((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app ((ihom D).obj D)).app (op ⦋0⦌)
        (familyToSquareVertex (g ≫ t)) :=
    (familyToSquareVertex_pre g (t ≫ (pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app D)).trans
      ((congrArg familyToSquareVertex (Category.assoc g t _).symm).trans
        (familyToSquareVertex_swap (g ≫ t)).symm)
  have htgt : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map ((pre g).app D)).app (op ⦋0⦌)
      (familyToSquareVertex t) = familyToSquareVertex (g ≫ t) :=
    familyToSquareVertex_pre g t
  obtain ⟨p, q, hwl⟩ := natTransWhiskerLeft_eq g (f := a) (g := b) rfl rfl
  have h_eq : (mapHomotopyCategory ((pre g).app D)).obj (functorHomotopyObj (𝟙 D)) =
      functorHomotopyObj g :=
    congrArg mk ((functionSpaceVertexEquiv_pre g (𝟙 D)).trans (congrArg _ (Category.comp_id g)))
  have hψ : eqToHom h_eq.symm ≫
      (mapHomotopyCategory ((pre g).app D)).map (𝟙 (functorHomotopyObj (𝟙 D))) ≫
      eqToHom h_eq = 𝟙 (functorHomotopyObj g) := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  rw [hwl, ← hψ]
  exact hasSquareMap_map_cast ((pre g).app D) h1 hsrc htgt p q h_eq.symm h_eq

theorem doubleLoop_symmetry {D : SSet.{u}} [D.Quasicategory]
    (hD : IsPointed D) (hlim : AdmitsFiniteLimits D)
    {t : D ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D} (ht : IsLoopSection t) :
    let Ω := loopFunctor t
    let σ₁ := familyToSquareVertex (Ω ≫ t)
    let σ₂ := familyToSquareVertex (t ≫ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map Ω)
    ∃ (inv : functorHomotopyObj Ω ⟶ functorHomotopyObj Ω)
      (swap : functorHomotopyObj (Ω ≫ Ω) ⟶ functorHomotopyObj (Ω ≫ Ω)),
      IsIso inv ∧ inv ≫ inv = 𝟙 _ ∧
      IsIso swap ∧ swap ≫ swap = 𝟙 _ ∧
      HasSquareMap σ₂ σ₁ swap (𝟙 (functorHomotopyObj Ω)) ∧
      swap = natTransWhiskerRight Ω rfl rfl inv ∧
      swap = natTransWhiskerLeft Ω rfl rfl inv := by
  intro Ω σ₁ σ₂
  let Q : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  let E : SSet.{u} := (ihom D).obj D
  let σ₀ := familyToSquareVertex t
  have : E.Quasicategory := functorSimplicialSet_quasicategory D D
  have : E.op.Quasicategory := quasicategory_op
  obtain ⟨M, H, hσ₀_loop, hσ₁_loop, hσ₂_loop, hM_s0_row, hM_s0_col, hM_s1, hM_s2,
    hMrot_s0_row, hMrot_s0_col, hMrot_s2, hMrot_s1_swap, hM00, hM10, hM01, hM11, hH₀₀, hH₁₁⟩ :=
    exists_doubleLoopCube_rot_homotopy hD hlim ht
  let M_rot := smallNerveMap (orderIsoToHom rotSq2).monotone.functor ≫ M
  let opSq (q : ((ihom Q).obj E) _⦋0⦌) : ((ihom Q).obj E.op) _⦋0⦌ :=
    (squaresOpIso E).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm q)
  have hopSq_eq (q : ((ihom Q).obj E) _⦋0⦌) :
      opSq q = functionSpaceVertexEquiv Q E.op (oppositeSquare ((functionSpaceVertexEquiv Q E).symm q)) := by
    dsimp only [opSq]
    have h := squaresOpIso_hom_app ((functionSpaceVertexEquiv Q E).symm q)
    rwa [Equiv.apply_symm_apply] at h
  have hopSq_swap (q : ((ihom Q).obj E) _⦋0⦌) :
      opSq (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app E).app (op ⦋0⦌) q) =
        functionSpaceVertexEquiv Q E.op
          ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ oppositeSquare ((functionSpaceVertexEquiv Q E).symm q)) := by
    rw [hopSq_eq]
    congr 1
  -- Extract the two middle components `α` at `⟨⟨1,1⟩,⟨0,0⟩⟩` and `β` at `⟨⟨0,0⟩,⟨1,1⟩⟩`.
  have hMrot00 : M_rot.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Sq2))) =
      SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (𝟙 D)) :=
    (congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans hM00
  have hMrot10 : M_rot.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨0, 0⟩⟩ : Sq2))) =
      SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D Ω) :=
    (congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans hM01
  have hMrot01 : M_rot.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨1, 1⟩⟩ : Sq2))) =
      SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D Ω) :=
    (congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans hM10
  have hMrot11 : M_rot.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨1, 1⟩⟩ : Sq2))) =
      SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (Ω ≫ Ω)) :=
    (congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans hM11
  let α : mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D Ω)) ⟶
      mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D Ω)) :=
    eqToHom (congrArg mk hM10.symm) ≫
      natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨0, 0⟩⟩ : Sq2))) ≫
      eqToHom (congrArg mk hMrot10)
  let β : mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D Ω)) ⟶
      mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D Ω)) :=
    eqToHom (congrArg mk hM01.symm) ≫
      natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨1, 1⟩⟩ : Sq2))) ≫
      eqToHom (congrArg mk hMrot01)
  have hface_map {f : Sq →o Sq2} {s₁ s₂ : Q ⟶ E.op}
      (hs₁ : sqIsoSmall.{u}.hom ≫ smallNerveMap f.monotone.functor ≫ M = s₁)
      (hs₂ : sqIsoSmall.{u}.hom ≫ smallNerveMap f.monotone.functor ≫ M_rot = s₂)
      {X X' Y Y' : E.op _⦋0⦌}
      (hX : M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (f ⟨0, 0⟩))) = X)
      (hX' : M_rot.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (f ⟨0, 0⟩))) = X')
      (hY : M.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (f ⟨1, 1⟩))) = Y)
      (hY' : M_rot.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (f ⟨1, 1⟩))) = Y') :
      HasSquareMap (functionSpaceVertexEquiv Q E.op s₁) (functionSpaceVertexEquiv Q E.op s₂)
        (eqToHom (congrArg mk hX.symm) ≫
          natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (f ⟨0, 0⟩))) ≫
          eqToHom (congrArg mk hX'))
        (eqToHom (congrArg mk hY.symm) ≫
          natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (f ⟨1, 1⟩))) ≫
          eqToHom (congrArg mk hY')) := by
    subst hs₁ hs₂ hX hX' hY hY'
    let k : Q ⟶ smallNerve.{u} Sq2 := sqIsoSmall.{u}.hom ≫ smallNerveMap f.monotone.functor
    have hk_v (i j : Fin 2) : k.app (op ⦋0⦌) (squareShapeVertex i j) =
        nerveVertex (AsSmall.up.obj (f ⟨i, j⟩)) := by
      dsimp only [k]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, sqIsoSmall_hom_app]
      exact ComposableArrows.ext₀ rfl
    have hsm := hasSquareMap_of_homotopy
      (homotopyCast (Category.assoc sqIsoSmall.{u}.hom (smallNerveMap f.monotone.functor) M).symm
        (Category.assoc sqIsoSmall.{u}.hom (smallNerveMap f.monotone.functor) M_rot).symm
        (homotopyPrecomp k (H : SSet.Homotopy M M_rot)))
    have hc (i j : Fin 2) :
        natTransComponent (natTransHom
          (homotopyCast (Category.assoc sqIsoSmall.{u}.hom (smallNerveMap f.monotone.functor) M).symm
            (Category.assoc sqIsoSmall.{u}.hom (smallNerveMap f.monotone.functor) M_rot).symm
            (homotopyPrecomp k (H : SSet.Homotopy M M_rot))))
          (squareShapeVertex i j) =
        eqToHom (congrArg (fun v => mk (M.app (op ⦋0⦌) v)) (hk_v i j)) ≫
        natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (f ⟨i, j⟩))) ≫
        eqToHom (congrArg (fun v => mk (M_rot.app (op ⦋0⦌) v)) (hk_v i j).symm) := by
      rw [← natTransWhiskerLeft_natTransHom k (Category.assoc sqIsoSmall.{u}.hom _ M)
          (Category.assoc sqIsoSmall.{u}.hom _ M_rot) (H : SSet.Homotopy M M_rot) _ (homotopyCast_h _ _ _),
        natTransComponent_whiskerLeft_eq, natTransComponent_eq_of_vertex_eq (natTransHom H) (hk_v i j)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hc 0 0, hc 1 1] at hsm
    have hX0 := congrArg (fun v => mk (M.app (op ⦋0⦌) v)) (hk_v 0 0)
    have hX0' := congrArg (fun v => mk (M_rot.app (op ⦋0⦌) v)) (hk_v 0 0)
    have hY0 := congrArg (fun v => mk (M.app (op ⦋0⦌) v)) (hk_v 1 1)
    have hY0' := congrArg (fun v => mk (M_rot.app (op ⦋0⦌) v)) (hk_v 1 1)
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using
      hasSquareMap_eqToHom hsm hX0.symm hX0' hY0.symm hY0'
  -- Face 1 (`fixSnd (0, 0)`): `α = 𝟙`.
  have hH₀₀_id : eqToHom (congrArg mk hM00.symm) ≫
      natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Sq2))) ≫
      eqToHom (congrArg mk hMrot00) =
      𝟙 (mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (𝟙 D)))) := by
    rw [hH₀₀, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl]
  have hH₁₁_id : eqToHom (congrArg mk hM11.symm) ≫
      natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨1, 1⟩⟩ : Sq2))) ≫
      eqToHom (congrArg mk hMrot11) =
      𝟙 (mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (Ω ≫ Ω)))) := by
    rw [hH₁₁, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl]
  have hface1 : HasSquareMap (opSq σ₀) (opSq σ₀)
      (𝟙 (mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (𝟙 D))))) α := by
    have h := hface_map hM_s0_row hMrot_s0_row hM00 hMrot00 hM10 hMrot10
    change HasSquareMap _ _
      (eqToHom (congrArg mk hM00.symm) ≫
        natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Sq2))) ≫
        eqToHom (congrArg mk hMrot00))
      (eqToHom (congrArg mk hM10.symm) ≫
        natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨0, 0⟩⟩ : Sq2))) ≫
        eqToHom (congrArg mk hMrot10)) at h
    rw [← hopSq_eq, hH₀₀_id] at h
    exact h
  have hα_id : α = 𝟙 _ :=
    (isSuspensionSquare_squaresOpIso_iff.mpr hσ₀_loop).existsUnique
      (isZeroSquare_squaresOpIso_iff.mpr hσ₀_loop.toIsZeroSquare) (𝟙 _) |>.unique hface1
      (HasSquareMap.id (isZeroSquare_squaresOpIso_iff.mpr hσ₀_loop.toIsZeroSquare).zero_zero
        (isZeroSquare_squaresOpIso_iff.mpr hσ₀_loop.toIsZeroSquare).one_one)
  -- Face 2 (`fixFst (0, 0)`): `HasSquareMap (opSq σ₀) (opSq σ₀.swap) (𝟙) β`.
  have hface2 : HasSquareMap (opSq σ₀)
      (opSq (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app E).app (op ⦋0⦌) σ₀))
      (𝟙 (mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (𝟙 D))))) β := by
    have h := hface_map hM_s0_col hMrot_s0_col hM00 hMrot00 hM01 hMrot01
    change HasSquareMap _ _
      (eqToHom (congrArg mk hM00.symm) ≫
        natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Sq2))) ≫
        eqToHom (congrArg mk hMrot00))
      (eqToHom (congrArg mk hM01.symm) ≫
        natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨1, 1⟩⟩ : Sq2))) ≫
        eqToHom (congrArg mk hMrot01)) at h
    rw [← hopSq_eq, ← hopSq_swap, hH₀₀_id] at h
    exact h
  -- Dualize `β` back to `inv : functorHomotopyObj Ω ⟶ functorHomotopyObj Ω`.
  obtain ⟨β_edge, hβ_edge⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom β
  obtain ⟨inv_edge, hinv_edge⟩ := opEdge_surjective
    (y := functionSpaceVertexEquiv D D Ω) (z := functionSpaceVertexEquiv D D Ω) β_edge
  let inv : functorHomotopyObj Ω ⟶ functorHomotopyObj Ω := homMk inv_edge
  have hβ_eq : β = homMk (opEdge inv_edge) := by rw [← hβ_edge, hinv_edge]; rfl
  have hinv_sq : HasSquareMap (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app E).app (op ⦋0⦌) σ₀) σ₀
      inv (𝟙 (functorHomotopyObj (𝟙 D))) := by
    have h1 : (𝟙 (mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (𝟙 D))))) =
        homMk (opEdge (Edge.id (functionSpaceVertexEquiv D D (𝟙 D)))) :=
      (HomotopyCategory.homMk_id _).symm
    have h2 : (𝟙 (functorHomotopyObj (𝟙 D))) =
        homMk (Edge.id (functionSpaceVertexEquiv D D (𝟙 D))) :=
      (HomotopyCategory.homMk_id _).symm
    rw [hβ_eq, h1] at hface2
    rw [h2]
    exact hasSquareMap_squaresOpIso_iff.mp hface2
  have hinv_sq_swap : HasSquareMap σ₀ (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app E).app (op ⦋0⦌) σ₀)
      inv (𝟙 (functorHomotopyObj (𝟙 D))) := by
    have h := hasSquareMap_swap_both hinv_sq
    rwa [swap_swap_square] at h
  have hinv_inv : inv ≫ inv = 𝟙 _ := by
    have hcomp := hinv_sq_swap.comp hinv_sq
    rw [Category.id_comp] at hcomp
    exact (IsLoopSquare.existsUnique hσ₀_loop.toIsZeroSquare hσ₀_loop (𝟙 _)).unique hcomp
      (HasSquareMap.id hσ₀_loop.zero_zero hσ₀_loop.one_one)
  have hinv_iso : IsIso inv := ⟨inv, hinv_inv, hinv_inv⟩
  -- Define `swap : Ω ≫ Ω ⟶ Ω ≫ Ω` as the unique square map `σ₂ ⟶ σ₁` over `𝟙 Ω`.
  obtain ⟨swap, hswap_sq, -⟩ :=
    IsLoopSquare.existsUnique hσ₂_loop.toIsZeroSquare hσ₁_loop (𝟙 (functorHomotopyObj Ω))
  -- Face 3 (`fixSnd (1, 1)`): `HasSquareMap (opSq σ₁) (opSq σ₂) β (𝟙)`.
  have hface3 : HasSquareMap (opSq σ₁) (opSq σ₂) β
      (𝟙 (mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (Ω ≫ Ω))))) := by
    have h := hface_map hM_s1 hMrot_s2 hM01 hMrot01 hM11 hMrot11
    change HasSquareMap _ _
      (eqToHom (congrArg mk hM01.symm) ≫
        natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨0, 0⟩, ⟨1, 1⟩⟩ : Sq2))) ≫
        eqToHom (congrArg mk hMrot01))
      (eqToHom (congrArg mk hM11.symm) ≫
        natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨1, 1⟩⟩ : Sq2))) ≫
        eqToHom (congrArg mk hMrot11)) at h
    rw [← hopSq_eq, ← hopSq_eq, hH₁₁_id] at h
    exact h
  have hface3_E : HasSquareMap σ₂ σ₁ (𝟙 (functorHomotopyObj (Ω ≫ Ω))) inv := by
    have h1 : (𝟙 (mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (Ω ≫ Ω))))) =
        homMk (opEdge (Edge.id (functionSpaceVertexEquiv D D (Ω ≫ Ω)))) :=
      (HomotopyCategory.homMk_id _).symm
    have h2 : (𝟙 (functorHomotopyObj (Ω ≫ Ω))) =
        homMk (Edge.id (functionSpaceVertexEquiv D D (Ω ≫ Ω))) :=
      (HomotopyCategory.homMk_id _).symm
    rw [hβ_eq, h1] at hface3
    rw [h2]
    exact hasSquareMap_squaresOpIso_iff.mp hface3
  have hΩ_inv_sq : HasSquareMap σ₁ σ₁ (natTransWhiskerRight Ω rfl rfl inv) inv := by
    have h := hasSquareMap_comp_family inv t
    have heq0 : (Ω ≫ t) ≫ evalAtVertex (squareShapeVertex 0 0) D = Ω ≫ Ω :=
      Category.assoc Ω t _
    have heq1 : (Ω ≫ t) ≫ evalAtVertex (squareShapeVertex 1 1) D = Ω :=
      (Category.assoc Ω t _).trans (by rw [ht.comp_evalAtVertex_one_one, Category.comp_id])
    have h' := hasSquareMap_eqToHom h
      (congrArg functorHomotopyObj heq0.symm) (congrArg functorHomotopyObj heq0)
      (congrArg functorHomotopyObj heq1.symm) (congrArg functorHomotopyObj heq1)
    have h0 : eqToHom (congrArg functorHomotopyObj heq0.symm) ≫
        natTransWhiskerRight (t ≫ evalAtVertex (squareShapeVertex 0 0) D)
          (Category.assoc Ω t _).symm (Category.assoc Ω t _).symm inv ≫
        eqToHom (congrArg functorHomotopyObj heq0) =
        natTransWhiskerRight Ω rfl rfl inv := by
      simp only [natTransWhiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      rfl
    have h1 : eqToHom (congrArg functorHomotopyObj heq1.symm) ≫
        natTransWhiskerRight (t ≫ evalAtVertex (squareShapeVertex 1 1) D)
          (Category.assoc Ω t _).symm (Category.assoc Ω t _).symm inv ≫
        eqToHom (congrArg functorHomotopyObj heq1) = inv := by
      have hgen : ∀ (k : D ⟶ D) (hk : k = 𝟙 D) (p : Ω ≫ k = (Ω ≫ t) ≫ evalAtVertex (squareShapeVertex 1 1) D)
          (q : (Ω ≫ t) ≫ evalAtVertex (squareShapeVertex 1 1) D = Ω),
          eqToHom (congrArg functorHomotopyObj q.symm) ≫
            natTransWhiskerRight k p p inv ≫
            eqToHom (congrArg functorHomotopyObj q) = inv := by
        intro k hk p q
        subst hk
        have hsub := natTransWhiskerRight_id_functor (f := Ω) (g := Ω) (Category.comp_id Ω) (Category.comp_id Ω) inv
        simpa only [natTransWhiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
          eqToHom_refl, Category.id_comp, Category.comp_id] using hsub
      exact hgen _ ht.comp_evalAtVertex_one_one (Category.assoc Ω t _).symm heq1
    rwa [h0, h1] at h'
  have hswap_eq_Ωinv : swap = natTransWhiskerRight Ω rfl rfl inv := by
    have hcomp := hswap_sq.comp hΩ_inv_sq
    rw [Category.id_comp] at hcomp
    have hmul : swap ≫ natTransWhiskerRight Ω rfl rfl inv = 𝟙 _ :=
      (IsLoopSquare.existsUnique hσ₂_loop.toIsZeroSquare hσ₁_loop inv).unique hcomp hface3_E
    have hΩinv2 : natTransWhiskerRight Ω rfl rfl inv ≫ natTransWhiskerRight Ω rfl rfl inv = 𝟙 _ := by
      rw [← natTransWhiskerRight_comp Ω rfl rfl rfl, hinv_inv, natTransWhiskerRight_id]
    have h := congrArg (· ≫ natTransWhiskerRight Ω rfl rfl inv) hmul
    rw [Category.assoc, hΩinv2, Category.comp_id, Category.id_comp] at h
    exact h
  have hswap_inv : swap ≫ swap = 𝟙 _ := by
    rw [hswap_eq_Ωinv, ← natTransWhiskerRight_comp Ω rfl rfl rfl, hinv_inv, natTransWhiskerRight_id]
  have hswap_iso : IsIso swap := ⟨swap, hswap_inv, hswap_inv⟩
  -- Face 4 (`fixFst (1, 1)`): `HasSquareMap (opSq σ₂) (opSq σ₁.swap) (𝟙) (𝟙)`.
  have hface4 : HasSquareMap (opSq σ₂)
      (opSq (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app E).app (op ⦋0⦌) σ₁))
      (𝟙 (mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D Ω))))
      (𝟙 (mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (Ω ≫ Ω))))) := by
    have h := hface_map hM_s2 hMrot_s1_swap hM10 hMrot10 hM11 hMrot11
    change HasSquareMap _ _
      (eqToHom (congrArg mk hM10.symm) ≫
        natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨0, 0⟩⟩ : Sq2))) ≫
        eqToHom (congrArg mk hMrot10))
      (eqToHom (congrArg mk hM11.symm) ≫
        natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨1, 1⟩⟩ : Sq2))) ≫
        eqToHom (congrArg mk hMrot11)) at h
    rw [← hopSq_eq, ← hopSq_swap, hH₁₁_id] at h
    have hα' : eqToHom (congrArg mk hM10.symm) ≫
        natTransComponent (natTransHom H) (nerveVertex (AsSmall.up.obj (⟨⟨1, 1⟩, ⟨0, 0⟩⟩ : Sq2))) ≫
        eqToHom (congrArg mk hMrot10) = 𝟙 _ := hα_id
    rw [hα'] at h
    exact h
  have hface4_E : HasSquareMap (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app E).app (op ⦋0⦌) σ₁) σ₂
      (𝟙 (functorHomotopyObj (Ω ≫ Ω))) (𝟙 (functorHomotopyObj Ω)) := by
    have h1 : (𝟙 (mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D Ω)))) =
        homMk (opEdge (Edge.id (functionSpaceVertexEquiv D D Ω))) := (HomotopyCategory.homMk_id _).symm
    have h2 : (𝟙 (mk (SSet.opObjEquiv.symm (functionSpaceVertexEquiv D D (Ω ≫ Ω))))) =
        homMk (opEdge (Edge.id (functionSpaceVertexEquiv D D (Ω ≫ Ω)))) :=
      (HomotopyCategory.homMk_id _).symm
    have h3 : (𝟙 (functorHomotopyObj Ω)) = homMk (Edge.id (functionSpaceVertexEquiv D D Ω)) :=
      (HomotopyCategory.homMk_id _).symm
    have h4 : (𝟙 (functorHomotopyObj (Ω ≫ Ω))) =
        homMk (Edge.id (functionSpaceVertexEquiv D D (Ω ≫ Ω))) := (HomotopyCategory.homMk_id _).symm
    rw [h1, h2] at hface4
    rw [h3, h4]
    exact hasSquareMap_squaresOpIso_iff.mp hface4
  have hinvΩ_sq : HasSquareMap (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app E).app (op ⦋0⦌) σ₁) σ₁
      (natTransWhiskerLeft Ω rfl rfl inv) (𝟙 (functorHomotopyObj Ω)) :=
    hasSquareMap_pre_inv Ω t hinv_sq
  have hswap_eq_invΩ : swap = natTransWhiskerLeft Ω rfl rfl inv := by
    have hcomp := hface4_E.comp hswap_sq
    rw [Category.id_comp, Category.id_comp] at hcomp
    exact (IsLoopSquare.existsUnique hσ₁_loop.toIsZeroSquare.swap hσ₁_loop (𝟙 _)).unique hcomp hinvΩ_sq
  exact ⟨inv, swap, hinv_iso, hinv_inv, hswap_iso, hswap_inv, hswap_sq, hswap_eq_Ωinv, hswap_eq_invΩ⟩

end HigherAlgebra.Spectra
