module

public import HigherToposTheory.Chapter6.RealizationConnectivityCells
public import LeanFormalizations.Quasicategories.CategoricalInverses
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import LeanFormalizations.Quasicategories.WeakContractibility
import HigherToposTheory.Chapter1.SmallObjectPreservation
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import LeanFormalizations.Quasicategories.CategoricalAnodyneSequential
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPushoutGluing
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.SimplicialSlicePullbackLifting
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Cells of high dimension and contractibility in low degrees

Fix a natural number `N`. A Kan complex `Z` has the right lifting property against the boundary
inclusions `∂Δ[d] ⟶ Δ[d]` with `d > N` when its homotopy groups in degrees at least `N` are trivial.
These boundary inclusions form the class `boundaryAbove N` of `HigherToposTheory`.

* `AttachesHighCells N i` says that `i` is a monomorphism which is surjective in degrees at most
  `N`. Such a map only attaches cells of dimension greater than `N`. So it has the left lifting
  property against every map with the right lifting property against these boundary inclusions.
* `highCells N` consists of these boundary inclusions and the right horn inclusions. Every
  map factors as a map in the saturation of `highCells N` followed by a map with the right lifting
  property (`exists_highCells_factorization`).
* `IsLowContractible N A` says that every map from `A` to a Kan complex `Z` as above is homotopic
  to a constant map. This is contractibility of `A` as far as it is visible in low degrees. The
  property is invariant under weak homotopy equivalences (`isLowContractible_iff_of_isIso`) and
  under maps in the saturation of `highCells N` (`isLowContractible_iff_of_llp`).
* A Kan complex `Z` as above that is low contractible is contractible
  (`IsLowContractible.rlp_monomorphisms`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open HigherToposTheory.RealizationConnectivity
  (boundaryAbove boundaryAbove_rlp_iff hasLiftingProperty_of_surjective_through)
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

/-! ### Attaching cells of high dimension -/

/-- The boundary inclusions of dimension greater than `N` and the right horn inclusions. -/
@[expose] def highCells (N : ℕ) : MorphismProperty SSet.{u} :=
  MorphismProperty.ofHoms (fun d : { d : ℕ // N < d } ↦ (boundary.{u} d.1).ι) ⊔ rightHornInclusions

/-- Lifting against `highCells N` is lifting against its two parts. -/
theorem highCells_rlp_iff (N : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y) :
    (highCells N).rlp p ↔ (boundaryAbove N).rlp p ∧ rightFibrations p := by
  rw [boundaryAbove_rlp_iff]
  constructor
  · exact fun h ↦ ⟨fun d hd ↦ h _ (Or.inl (MorphismProperty.ofHoms.mk
      (⟨d, hd⟩ : { d : ℕ // N < d }))), fun _ _ i hi ↦ h i (Or.inr hi)⟩
  · rintro ⟨h₁, h₂⟩ _ _ _ (⟨⟨d, hd⟩⟩ | hi)
    · exact h₁ d hd
    · exact h₂ _ hi

/-- A monomorphism that is surjective in degrees at most `N`. It attaches only cells of dimension
greater than `N`. -/
structure AttachesHighCells (N : ℕ) {X Y : SSet.{u}} (i : X ⟶ Y) : Prop where
  /-- The map is a monomorphism. -/
  mono : Mono i
  /-- The map is surjective in low degrees. -/
  surjective : ∀ e ≤ N, Function.Surjective (i.app (op ⦋e⦌))

namespace AttachesHighCells

variable {N : ℕ}

theorem llp_boundaryAbove {X Y : SSet.{u}} {i : X ⟶ Y} (h : AttachesHighCells N i) :
    (boundaryAbove N).rlp.llp i := by
  intro A B p hp
  have := h.mono
  exact hasLiftingProperty_of_surjective_through i p N h.surjective
    ((boundaryAbove_rlp_iff p N).1 hp)

theorem llp_highCells {X Y : SSet.{u}} {i : X ⟶ Y} (h : AttachesHighCells N i) :
    (highCells N).rlp.llp i :=
  fun _ _ p hp ↦ h.llp_boundaryAbove p ((highCells_rlp_iff N p).1 hp).1

/-- The boundary inclusions of dimension greater than `N` attach only cells of high dimension. -/
theorem boundary_ι {d : ℕ} (hd : N < d) : AttachesHighCells N (boundary.{u} d).ι := by
  refine ⟨inferInstance, fun e he x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
  rw [boundary_obj_eq_univ e d (by omega)]
  trivial

/-- The skeleton of dimension `N` of a simplicial set contains all simplices of dimension at
most `N`. -/
theorem skeleton (N : ℕ) (X : SSet.{u}) : AttachesHighCells N (X.skeleton (N + 1)).ι where
  mono := inferInstance
  surjective e he x := ⟨⟨x, X.mem_skeleton x (by omega)⟩, rfl⟩

/-- Let `i` attach only cells of high dimension, and let `Z` lift against the boundaries of high
dimension. Then restriction along `i` on function complexes into `Z` is a trivial fibration. -/
theorem hasLiftingProperty_pre {A B K L : SSet.{u}} {i : A ⟶ B} (hi : AttachesHighCells N i)
    (k : K ⟶ L) [Mono k] (Z : SSet.{u}) (hZ : (boundaryAbove N).rlp (terminal.from Z)) :
    HasLiftingProperty k ((pre i).app Z) := by
  have := hi.mono
  let sq := Functor.PullbackObjObj.ofIsTerminal internalHom i (terminal.from Z) terminalIsTerminal
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i k
  change HasLiftingProperty k sq.π
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff pp sq]
  refine llp_boundaryAbove (N := N) ⟨mono_pushoutProduct pp, fun e he x ↦ ?_⟩ _ hZ
  obtain ⟨a, ha⟩ := hi.surjective e he x.1
  let y : (A ⊗ L : SSet.{u}) _⦋e⦌ := (a, x.2)
  have h : (pp.inr ≫ pp.ι).app (op ⦋e⦌) y = x := by
    rw [pp.inr_ι]
    exact Prod.ext ha rfl
  exact ⟨pp.inr.app (op ⦋e⦌) y, h⟩

end AttachesHighCells

/-- Every map is a map in the saturation of `highCells N` followed by a map with the right lifting
property against `highCells N`. -/
theorem exists_highCells_factorization (N : ℕ) {X Y : SSet.{u}} (f : X ⟶ Y) :
    ∃ (E : SSet.{u}) (i : X ⟶ E) (p : E ⟶ Y),
      (highCells N).rlp.llp i ∧ (highCells N).rlp p ∧ i ≫ p = f := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let I : MorphismProperty SSet.{u} := MorphismProperty.ofHoms (fun d : ℕ ↦ (boundary.{u} d).ι)
  let J : MorphismProperty SSet.{u} :=
    MorphismProperty.ofHoms (fun x : (Σ n : ℕ, Fin (n + 2)) ↦ (horn.{u} (x.1 + 1) x.2).ι)
  have : Small.{u} (I ⊔ J).toSet := by
    rw [show (I ⊔ J).toSet = I.toSet ∪ J.toSet from rfl]
    exact small_union _ _
  have hle : highCells.{u} N ≤ I ⊔ J := by
    rintro _ _ _ (⟨⟨d, hd⟩⟩ | ⟨i, hi⟩)
    · exact Or.inl (MorphismProperty.ofHoms.mk d)
    · exact Or.inr (MorphismProperty.ofHoms.mk (⟨_, i⟩ : Σ n : ℕ, Fin (n + 2)))
  have : MorphismProperty.IsSmall.{u} (highCells.{u} N) :=
    ⟨small_of_injective (β := (I ⊔ J).toSet) (f := fun a ↦ ⟨a.val, hle a.val.hom a.property⟩)
      fun a b h ↦ Subtype.ext (congrArg (fun c : (I ⊔ J).toSet ↦ c.val) h)⟩
  obtain ⟨d⟩ : Nonempty (MorphismProperty.MapFactorizationData
      (HigherToposTheory.weakSaturation.{u} (highCells N)) (highCells N).rlp f) :=
    let := HigherToposTheory.hasFunctorialFactorization_smallObject (highCells.{u} N)
    ⟨MorphismProperty.factorizationData _ _ f⟩
  exact ⟨d.Z, d.i, d.p, HigherToposTheory.weakSaturation_le_llp_rlp _ _ d.hi, d.hp, d.fac⟩

/-! ### Contractibility in low degrees -/

/-- Every map from `A` to a Kan complex without homotopy in degrees at least `N` is homotopic to a
constant map. -/
@[expose] def IsLowContractible (N : ℕ) (A : SSet.{u}) : Prop :=
  ∀ (Z : SSet.{u}) [Z.KanComplex], (boundaryAbove N).rlp (terminal.from Z) → ∀ f : A ⟶ Z,
    ∃ z : (⊤_ SSet.{u}) ⟶ Z, functionSpaceIsoClass f = functionSpaceIsoClass (terminal.from A ≫ z)

variable {N : ℕ}

/-- If `B` is low contractible and is obtained from `A` by attaching cells of high dimension, then
`A` is low contractible. -/
theorem IsLowContractible.of_attachesHighCells {A B : SSet.{u}} {i : A ⟶ B}
    (hi : AttachesHighCells N i) (h : IsLowContractible N B) : IsLowContractible N A := by
  intro Z _ hZ f
  have := hi.llp_boundaryAbove _ hZ
  have sq : CommSq f i (terminal.from Z) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨z, hz⟩ := h Z hZ sq.lift
  refine ⟨z, ?_⟩
  have := congrArg ((hoFunctor ⋙ isomorphismClasses).map ((pre i).app Z)) hz
  rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, sq.fac_left] at this
  rw [this, ← Category.assoc, terminal.comp_from]

private theorem isLowContractible_iff_of_bijective {A B : SSet.{u}} (i : A ⟶ B)
    (h : ∀ (Z : SSet.{u}) [Z.KanComplex], (boundaryAbove N).rlp (terminal.from Z) →
      Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((pre i).app Z))) :
    IsLowContractible N A ↔ IsLowContractible N B := by
  constructor
  · intro hA Z _ hZ f
    obtain ⟨z, hz⟩ := hA Z hZ (i ≫ f)
    refine ⟨z, (h Z hZ).1 ?_⟩
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, hz, ← Category.assoc,
      terminal.comp_from]
  · intro hB Z _ hZ f
    obtain ⟨y, hy⟩ := (h Z hZ).2 (functionSpaceIsoClass f)
    obtain ⟨g, rfl⟩ := functionSpaceIsoClass_surjective _ _ y
    obtain ⟨z, hz⟩ := hB Z hZ g
    refine ⟨z, ?_⟩
    rw [← hy, hz, pre_functionSpaceIsoClass, ← Category.assoc, terminal.comp_from]

/-- Contractibility in low degrees is invariant under weak homotopy equivalences. -/
theorem isLowContractible_iff_of_isIso {A B : SSet.{u}} (i : A ⟶ B)
    (hi : IsIso (toKanHomotopyCategory.map i)) : IsLowContractible N A ↔ IsLowContractible N B :=
  isLowContractible_iff_of_bijective i fun Z _ _ ↦ by
    have : ((ihom A).obj Z).KanComplex := inferInstance
    have : ((ihom B).obj Z).KanComplex := inferInstance
    exact bijective_hoIsoClasses_of_kanHomotopyInverse
      ((isIso_toKanHomotopyCategory_map_iff_pre i).1 hi Z)

/-- Contractibility in low degrees is invariant under maps in the saturation of `highCells N`. -/
theorem isLowContractible_iff_of_llp {A B : SSet.{u}} (i : A ⟶ B)
    (hi : (highCells N).rlp.llp i) : IsLowContractible N A ↔ IsLowContractible N B :=
  isLowContractible_iff_of_bijective i fun Z _ hZ ↦ by
    apply bijective_hoIsoClasses_of_rlp_monomorphisms
    intro K L k hk
    have : Mono k := hk
    apply hasLiftingProperty_pre_swap
    apply hi
    refine (highCells_rlp_iff N _).2 ⟨(boundaryAbove_rlp_iff _ N).2 fun d hd ↦ ?_,
      fun U V j hj ↦ ?_⟩
    · apply hasLiftingProperty_pre_swap
      exact (AttachesHighCells.boundary_ι hd).hasLiftingProperty_pre k Z hZ
    · apply hasLiftingProperty_pre_swap
      have ha : rightAnodyneExtensions j := fun _ _ q hq ↦ hq j hj
      exact anodyneExtensions.rlp_pre (Q := Z)
        (rightAnodyneExtensions_le_anodyneExtensions _ ha) k hk

private theorem isLowContractible_terminal : IsLowContractible N (⊤_ SSet.{u}) := by
  intro Z _ _ f
  refine ⟨f, ?_⟩
  rw [show terminal.from (⊤_ SSet.{u}) = 𝟙 _ from terminal.hom_ext _ _, Category.id_comp]

/-- A weakly contractible simplicial set is low contractible. -/
theorem IsLowContractible.of_isWeaklyContractible {A : SSet.{u}} (h : IsWeaklyContractible A) :
    IsLowContractible N A :=
  (isLowContractible_iff_of_isIso (terminal.from A) h).2 isLowContractible_terminal

open scoped SSet.modelCategoryQuillen in
/-- A Kan complex that is low contractible and has no homotopy in degrees at least `N` is
contractible. -/
theorem IsLowContractible.rlp_monomorphisms {Z : SSet.{u}} [Z.KanComplex]
    (h : IsLowContractible N Z) (hZ : (boundaryAbove N).rlp (terminal.from Z)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from Z) := by
  obtain ⟨z, hz⟩ := h Z hZ (𝟙 Z)
  obtain ⟨H⟩ := (functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).1 hz.symm
  have : (⊤_ SSet.{u}).KanComplex := by
    refine (HomotopicalAlgebra.isFibrant_iff _).2 ?_
    rw [show terminal.from (⊤_ SSet.{u}) = 𝟙 _ from terminal.hom_ext _ _]
    exact (SSet.modelCategoryQuillen.fibration_iff _).2 (SSet.modelCategoryQuillen.J.rlp.id_mem _)
  rw [← isWeaklyContractible_iff_rlp_monomorphisms]
  unfold IsWeaklyContractible
  rw [isIso_toKanHomotopyCategory_map_iff_of_kan]
  refine ⟨z, ⟨H⟩, ?_⟩
  rw [show z ≫ terminal.from Z = 𝟙 _ from terminal.hom_ext _ _]
  exact (functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).1 rfl

/-! ### Pullback along left fibrations -/

/-- Pullback along a left fibration preserves the saturation of `highCells N`. -/
theorem llp_pullback_of_leftFibration {X Y : SSet.{u}} {p : X ⟶ Y} (hp : leftFibrations p)
    {A B : Over Y} (i : A ⟶ B) (hi : (highCells N).rlp.llp i.left) :
    (highCells N).rlp.llp ((Over.pullback p).map i).left := by
  refine (slicePullback_llp_iff_generators p (highCells N) (highCells N).rlp).2 ?_ i hi
  rintro U V j (⟨⟨d, hd⟩⟩ | hj) b
  · have h := AttachesHighCells.boundary_ι.{u} hd
    set j := (boundary.{u} d).ι
    have := h.mono
    let J : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j
    have hsq : IsPullback (pullback.fst (j ≫ b) p) ((Over.pullback p).map J).left
        j (pullback.fst b p) := by
      have h : IsPullback (((Over.pullback p).map J).left ≫ pullback.snd b p)
          (pullback.fst (j ≫ b) p) p (j ≫ b) := by
        simpa [Over.pullback_map_left, J] using (IsPullback.of_hasPullback (j ≫ b) p).flip
      exact (h.of_right (by simp [Over.pullback_map_left, J])
        (IsPullback.of_hasPullback b p).flip).flip
    refine AttachesHighCells.llp_highCells ⟨MorphismProperty.of_isPullback
      (P := MorphismProperty.monomorphisms _) hsq h.mono, fun e he x ↦ ?_⟩
    obtain ⟨a, ha⟩ := h.surjective e he ((pullback.fst b p).app _ x)
    obtain ⟨y, -, hy⟩ := Types.exists_of_isPullback
      (hsq.map ((CategoryTheory.evaluation _ _).obj (op ⦋e⦌))) a x ha
    exact ⟨y, hy⟩
  · intro _ _ q hq
    exact (smoothMaps_of_leftFibrations hp) _ (fun _ _ q hq ↦ hq j hj) q
      ((highCells_rlp_iff N q).1 hq).2

end HigherAlgebra.SimplicialSet
