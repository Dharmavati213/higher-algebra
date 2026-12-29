module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.SimplicialSet.HighCells
public import HigherToposTheory.Chapter2.NCategories
public import HigherToposTheory.Chapter4.Cofinality
public import LeanFormalizations.Quasicategories.JoinExtensions
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.RelativeUndercategoryLifting
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.LeftHornRelativeOvercategoryLifting
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.PointUndercategoryInitial
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import LeanFormalizations.Quasicategories.UndercategoryLeftFibration

/-!
# Cofinality in low degrees

Fix a natural number `N`. Let `C` be a quasicategory with the right lifting property against the
boundary inclusions of dimension greater than `N`. For example, `C` can be an `n`-category with
`n + 1 ≤ N` (`IsNCategory.boundaryAbove_rlp`). A map `v : L ⟶ K` is low cofinal
(`IsLowCofinal N v`) when restriction of cocones along `v` is an equivalence for every diagram
`K ⟶ C` in every such `C`. Low cofinal maps preserve and detect colimits in `C`
(`IsLowCofinal.isColimitDiagram_iff`, `IsLowCofinal.hasColimitsOfShape`).

Two kinds of maps are low cofinal. Cofinal maps are. Maps in the saturation of `highCells N` are
too, because the pushout join of such a map with a monomorphism again attaches only cells of high
dimension, up to inner anodyne maps (`isLowCofinal_of_llp`).

The main criterion is `isLowCofinal_of_isLowContractible`. It is Quillen's Theorem A in low degrees:
a map `f : L ⟶ D` to a quasicategory is low cofinal if the fiber product of `L` with every
undercategory of `D` is contractible in low degrees. For the proof, factor `f` as a map in the
saturation of `highCells N` and a right fibration `p` that lifts against boundaries of high
dimension. The fibers of `p` are then contractible, so `p` is a trivial fibration.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet HigherAlgebra.SimplicialSet
open HigherToposTheory hiding terminalAugmentation
open LeanFormalizations.Quasicategories hiding simplicialJoin simplicialJoinBifunctor
  simplicialJoinInl simplicialJoinInl_naturality
open HigherToposTheory.RealizationConnectivity
  (boundaryAbove boundaryAbove_rlp_iff hasLiftingProperty_of_surjective_through)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Limits

/-! ### Lifting against pushout joins -/

private theorem mem_range_terminalAugmentation_id (X : SSet.{u}) (a : AugmentedSimplexCategoryᵒᵖ)
    (z : (terminalAugmentation.obj X).obj a) :
    z ∈ Set.range ((terminalAugmentation.map (𝟙 X)).app a) :=
  ⟨z, by rw [CategoryTheory.Functor.map_id]; rfl⟩

private theorem mem_range_terminalAugmentation {X Y : SSet.{u}} (f : X ⟶ Y) (N : ℕ)
    (hf : ∀ e ≤ N, Function.Surjective (f.app (op ⦋e⦌))) (c : ℕ) (hc : c ≤ N + 1)
    {a : AugmentedSimplexCategoryᵒᵖ} (ha : a = op (AugmentedSimplexCategory.ofVertexCount c))
    (z : (terminalAugmentation.obj Y).obj a) :
    z ∈ Set.range ((terminalAugmentation.map f).app a) := by
  subst ha
  cases c with
  | zero => exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩
  | succ c =>
    obtain ⟨y, hy⟩ := hf c (by omega) z
    exact ⟨y, hy⟩

/-- If `f` is surjective in low degrees, then so is its join with a fixed simplicial set. -/
private theorem simplicialJoin_map_surjective {X Y : SSet.{u}} (f : X ⟶ Y) (L : SSet.{u}) (N : ℕ)
    (hf : ∀ e ≤ N, Function.Surjective (f.app (op ⦋e⦌))) (e : ℕ) (he : e ≤ N) :
    Function.Surjective ((simplicialJoinBifunctor.map (f ×ₘ 𝟙 L)).app (op ⦋e⦌)) := by
  intro z
  obtain ⟨⟨c, p⟩, rfl⟩ := (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv Y L
    (op ⦋e⦌)).surjective z
  refine (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff f (𝟙 L)
    (op ⦋e⦌) c p).2 ⟨?_, mem_range_terminalAugmentation_id _ _ _⟩
  have h : c.val < e + 1 + 1 := c.isLt
  exact mem_range_terminalAugmentation f N hf c.val (by omega)
    (congrArg Prod.fst (joinCutObject_left (.of ⦋e⦌) c)) p.1

/-- The object `C` lifts against the pushout join of `j` with every monomorphism. -/
private def JoinLift {A B : SSet.{u}} (j : A ⟶ B) (C : SSet.{u}) : Prop :=
  ∀ ⦃K L Q : SSet.{u}⦄ (k : K ⟶ L) [Mono k] (s : simplicialJoin A L ⟶ Q)
    (t : simplicialJoin B K ⟶ Q) (_ : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ k))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K)) s t) (v : Q ⟶ simplicialJoin B L)
    (_ : s ≫ v = simplicialJoinBifunctor.map (j ×ₘ 𝟙 L))
    (_ : t ≫ v = simplicialJoinBifunctor.map (𝟙 B ×ₘ k)), HasLiftingProperty v (terminal.from C)

private theorem joinLift_of_attachesHighCells {N : ℕ} {C : SSet.{u}}
    (hC : (boundaryAbove N).rlp (terminal.from C)) {A B : SSet.{u}} {j : A ⟶ B}
    (hj : AttachesHighCells N j) : JoinLift j C := by
  intro K L Q k _ s t po v hs ht
  have := hj.mono
  have : Mono v := LeanFormalizations.Quasicategories.mono_of_isPushout_join j k po hs ht
  refine hasLiftingProperty_of_surjective_through v _ N ?_ ((boundaryAbove_rlp_iff _ N).1 hC)
  intro e he z
  obtain ⟨y, hy⟩ := simplicialJoin_map_surjective j L N hj.surjective e he z
  refine ⟨s.app _ y, ?_⟩
  rw [← hy, ← hs]
  rfl

private theorem joinLift_of_rightAnodyne {C : SSet.{u}} [C.Quasicategory] {A B : SSet.{u}}
    (j : A ⟶ B) (hj : rightAnodyneExtensions j) : JoinLift j C := by
  intro K L Q k _ s t po v hs ht
  exact innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join
    j hj k po hs ht _ ((SSet.innerFibration_iff _).1 inferInstance)

private theorem exists_pushoutJoin {A B K L : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) :
    ∃ (Q : SSet.{u}) (s : simplicialJoin A L ⟶ Q) (t : simplicialJoin B K ⟶ Q)
      (v : Q ⟶ simplicialJoin B L), IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ k))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K)) s t ∧
      s ≫ v = simplicialJoinBifunctor.map (j ×ₘ 𝟙 L) ∧
      t ≫ v = simplicialJoinBifunctor.map (𝟙 B ×ₘ k) := by
  have w : simplicialJoinBifunctor.map (𝟙 A ×ₘ k) ≫ simplicialJoinBifunctor.map (j ×ₘ 𝟙 L) =
      simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) ≫ simplicialJoinBifunctor.map (𝟙 B ×ₘ k) := by
    rw [← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp]
    simp
  exact ⟨_, _, _, pushout.desc _ _ w, IsPushout.of_hasPushout _ _, pushout.inl_desc _ _ _,
    pushout.inr_desc _ _ _⟩

/-- Lifting against pushout joins passes to the saturation. -/
private theorem joinLift_of_llp {C : SSet.{u}} (G : MorphismProperty SSet.{u})
    (hG : ∀ ⦃A B : SSet.{u}⦄ (j : A ⟶ B), G j → JoinLift j C)
    {A B : SSet.{u}} (i : A ⟶ B) (hi : G.rlp.llp i) : JoinLift i C := by
  intro K L Q k _ s t po v hs ht
  refine hasLiftingProperty_of_leftJoinExtensionsRelativeComparison
    i k _ po hs ht fun p ↦ hi _ ?_
  intro U V j hj
  obtain ⟨Q', s', t', v', po', hs', ht'⟩ := exists_pushoutJoin j k
  exact hasLiftingProperty_leftJoinExtensionsRelativeComparison_of_isPushout
    j k p _ po' hs' ht' (hG j hj k s' t' po' v' hs' ht')

private theorem trivialKanFibrations_restrict {A B C : SSet.{u}} (i : A ⟶ B) (hi : JoinLift i C)
    (p : B ⟶ C) :
    trivialKanFibrations (simplicialUndercategoryChange (r := i ≫ p) p i (𝟙 C) (by simp)) := by
  let q := terminal.from C
  apply (trivialKanFibrations_iff _).2
  intro m
  obtain ⟨Q, s, t, v, po, hs, ht⟩ := exists_pushoutJoin i (boundary.{u} m).ι
  have : HasLiftingProperty (boundary m).ι (simplicialUndercategoryRelativeComparison i p q) :=
    (hasLiftingProperty_join_iff_relativeUndercategory (boundary m).ι i q po.flip ht hs).1
      (hi _ s t po v hs ht) p
  let r := simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 _) (by simp)
  have : IsIso r := isIso_of_isTerminal (isTerminalSimplicialUndercategory terminalIsTerminal _)
    (isTerminalSimplicialUndercategory terminalIsTerminal _) r
  have : IsIso (pullback.fst (simplicialUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q
    (by simp)) r) := inferInstance
  rw [← simplicialUndercategoryRelativeComparison_fst i p q]
  infer_instance

/-! ### Low cofinal maps -/

/-- An `n`-category lifts against the boundary inclusions of dimension greater than `N`, for every
`N ≥ n + 1`. -/
theorem _root_.HigherToposTheory.IsNCategory.boundaryAbove_rlp {n : ℤ} {C : SSet.{u}}
    (h : IsNCategory n C) {N : ℕ} (hN : n + 1 ≤ N) :
    (boundaryAbove N).rlp (terminal.from C) := by
  refine (boundaryAbove_rlp_iff _ N).2 fun d hd ↦ ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨l, hl⟩ := (h.bijective_boundary_ι_comp (m := d) (by omega)).2 f
  exact ⟨⟨⟨l, hl, terminalIsTerminal.hom_ext _ _⟩⟩⟩

/-- Restriction of cocones along `v` is an equivalence for diagrams in every quasicategory that
lifts against the boundary inclusions of dimension greater than `N`. -/
@[expose] def IsLowCofinal (N : ℕ) {L K : SSet.{u}} (v : L ⟶ K) : Prop :=
  ∀ ⦃C : SSet.{u}⦄ [C.Quasicategory], (boundaryAbove N).rlp (terminal.from C) → ∀ p : K ⟶ C,
    SSet.categoricalEquivalences (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp))

variable {N : ℕ}

/-- Low cofinal maps are closed under composition. -/
theorem IsLowCofinal.comp {L K M : SSet.{u}} {v : L ⟶ K} {w : K ⟶ M}
    (hv : IsLowCofinal N v) (hw : IsLowCofinal N w) : IsLowCofinal N (v ≫ w) := by
  intro C _ hC p
  have h : simplicialUndercategoryChange (r := w ≫ p) p w (𝟙 C) (by simp) ≫
      simplicialUndercategoryChange (r := (v ≫ w) ≫ p) (w ≫ p) v (𝟙 C) (by simp) =
      simplicialUndercategoryChange (r := (v ≫ w) ≫ p) p (v ≫ w) (𝟙 C) (by simp) := by
    rw [simplicialUndercategoryChange_comp]
    simp only [Category.id_comp]
  rw [← h]
  refine MorphismProperty.comp_mem _ _ _ (hw hC p) ?_
  have := hv hC (w ≫ p)
  convert this using 2

/-- A cofinal map is low cofinal. -/
theorem isLowCofinal_of_isCofinal {L K : SSet.{u}} {v : L ⟶ K} (hv : IsCofinal v) :
    IsLowCofinal N v :=
  fun _ _ _ p ↦ hv.categoricalEquivalences_simplicialUndercategoryRestrict p

/-- A map in the saturation of `highCells N` is low cofinal. -/
theorem isLowCofinal_of_llp {L K : SSet.{u}} {v : L ⟶ K} (hv : (highCells N).rlp.llp v) :
    IsLowCofinal N v := by
  intro C _ hC p
  refine categoricalEquivalence_of_rlp_monomorphisms ?_
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  apply trivialKanFibrations_restrict
  refine joinLift_of_llp (highCells N) ?_ v hv
  rintro A B j (⟨⟨d, hd⟩⟩ | hj)
  · exact joinLift_of_attachesHighCells hC (AttachesHighCells.boundary_ι hd)
  · exact joinLift_of_rightAnodyne j fun _ _ q hq ↦ hq j hj

/-! ### Quillen's Theorem A in low degrees -/

/-- For a right fibration `p`, the fiber over `d` and the fiber product with the undercategory of
`d` are low contractible at the same time. -/
private theorem isLowContractible_fiber_iff {E D : SSet.{u}} [D.Quasicategory] {p : E ⟶ D}
    (hp : rightFibrations p) (d : D _⦋0⦌) :
    IsLowContractible N (pullback p (joinExtensionsProjection (SSet.const d : Δ[0] ⟶ D))) ↔
      IsLowContractible N (pullback p (SSet.const d : Δ[0] ⟶ D)) := by
  let v : (Δ[0] : SSet.{u}) ⟶ D := SSet.const d
  let q := joinExtensionsProjection v
  let a := (SSet.const (pointUndercategoryIdentity d) : (Δ[0] : SSet.{u}) ⟶ _)
  have ha : a ≫ q = v := by
    dsimp only [a, q, v]
    rw [SSet.const_comp, joinExtensionsProjection_app_identity]
  let j : Over.mk v ⟶ Over.mk q := Over.homMk a ha
  have hj : leftAnodyneExtensions j.left :=
    (isInitial_pointUndercategoryIdentity d).leftAnodyneExtensions_point
  have h : IsLowContractible N (pullback v p) ↔ IsLowContractible N (pullback q p) :=
    isLowContractible_iff_of_isIso ((Over.pullback p).map j).left
      (isIso_toKanHomotopyCategory_map_of_anodyneExtensions
        (leftAnodyneExtensions_le_anodyneExtensions _
          (leftAnodyne_pullback_of_rightFibrations hp j hj)))
  exact (isLowContractible_iff_of_isIso (pullbackSymmetry p q).hom inferInstance).trans
    (h.symm.trans (isLowContractible_iff_of_isIso (pullbackSymmetry v p).hom inferInstance))

/-- Quillen's Theorem A in low degrees. A map `f` to a quasicategory is low cofinal if its fiber
product with every undercategory is low contractible. -/
theorem isLowCofinal_of_isLowContractible {L D : SSet.{u}} [D.Quasicategory] (f : L ⟶ D)
    (h : ∀ d : D _⦋0⦌,
      IsLowContractible N (pullback f (joinExtensionsProjection (SSet.const d : Δ[0] ⟶ D)))) :
    IsLowCofinal N f := by
  obtain ⟨E, i, p, hi, hp, rfl⟩ := exists_highCells_factorization N f
  have hp' := (highCells_rlp_iff N p).1 hp
  refine (isLowCofinal_of_llp hi).comp (isLowCofinal_of_isCofinal ?_)
  apply isCofinal_of_trivialKanFibrations
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers p hp'.2
  intro v
  have e : v = SSet.const (SSet.yonedaEquiv v) :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  rw [e]
  set d := SSet.yonedaEquiv v
  let q := joinExtensionsProjection (SSet.const d : Δ[0] ⟶ D)
  have hq : leftFibrations q := leftFibrations_joinExtensionsProjection _
  let j : Over.mk (i ≫ p) ⟶ Over.mk p := Over.homMk i rfl
  have h1 : IsLowContractible N (pullback p q) :=
    (isLowContractible_iff_of_llp ((Over.pullback q).map j).left
      (llp_pullback_of_leftFibration hq j hi)).1 (h d)
  have h2 := (isLowContractible_fiber_iff hp'.2 d).1 h1
  have : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  have : KanComplex (pullback p (SSet.const d : Δ[0] ⟶ D)) :=
    kanComplex_pullback_of_rightFibrations p hp'.2 _
  let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso terminalIsTerminal
  have he : terminal.from (pullback p (SSet.const d : Δ[0] ⟶ D)) = pullback.snd p _ ≫ e.hom :=
    terminal.hom_ext _ _
  refine h2.rlp_monomorphisms ?_
  rw [he]
  exact (boundaryAbove N).rlp.comp_mem _ _
    ((boundaryAbove N).rlp.of_isPullback (IsPullback.of_hasPullback p _) hp'.1)
    (MorphismProperty.of_isIso _ _)

/-! ### Colimits along low cofinal maps -/

section
variable {L K C : SSet.{u}} [C.Quasicategory] {v : L ⟶ K}

private theorem IsLowCofinal.isHInitial_iff (hv : IsLowCofinal N v)
    (hC : (boundaryAbove N).rlp (terminal.from C)) (p : K ⟶ C)
    (x : (simplicialUndercategory p) _⦋0⦌) :
    SimplicialMap.IsHInitial
        ((simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)).app (op ⦋0⦌) x) ↔
      SimplicialMap.IsHInitial x :=
  SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (hv hC p)) x

/-- Let `v : L ⟶ K` be low cofinal. If `C` has colimits of shape `L`, then it has colimits of shape
`K`. -/
theorem IsLowCofinal.hasColimitsOfShape (hv : IsLowCofinal N v)
    (hC : (boundaryAbove N).rlp (terminal.from C)) (h : HasColimitsOfShape L C) :
    HasColimitsOfShape K C := by
  intro p
  obtain ⟨q, hq, hc⟩ := h (v ≫ p)
  let x := (simplicialUndercategoryVertexEquiv (v ≫ p)).symm ⟨q, hq⟩
  have hx : SimplicialMap.IsHInitial x :=
    (isInfinityColimit_iff_isHInitial _ x).1 ((isInfinityColimit_iff_isColimitDiagram _ x).2
      (by simpa only [x, Equiv.apply_symm_apply] using hc))
  let r := simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)
  let F := mapHomotopyCategory r
  let : F.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (hv hC p)).isEquivalence_mapHomotopyCategory
  let y := HomotopyCategory.objEquiv (F.objPreimage (HomotopyCategory.mk x))
  have hy : HomotopyCategory.mk y = F.objPreimage (HomotopyCategory.mk x) :=
    HomotopyCategory.objEquiv.symm_apply_apply _
  have e : HomotopyCategory.mk (r.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk x :=
    eqToIso (congrArg F.obj hy) ≪≫ F.objObjPreimageIso (HomotopyCategory.mk x)
  have hy' := (hv.isHInitial_iff hC p y).1
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).2 hx)
  exact ⟨_, (simplicialUndercategoryVertexEquiv p y).property,
    (isInfinityColimit_iff_isColimitDiagram p y).1 ((isInfinityColimit_iff_isHInitial p y).2 hy')⟩

/-- Let `v : L ⟶ K` be low cofinal. A cone of shape `K` in `C` is a colimit cone exactly when its
restriction along `v` is one. -/
theorem IsLowCofinal.isColimitDiagram_iff (hv : IsLowCofinal N v)
    (hC : (boundaryAbove N).rlp (terminal.from C))
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram c ↔
      IsColimitDiagram (simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) := by
  let p := simplicialJoinInl K Δ[0] ≫ c
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let r := simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)
  have h := (hv.isHInitial_iff hC p x).symm
  change _ ↔ SimplicialMap.IsHInitial (r.app (op ⦋0⦌) x) at h
  let c' := simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c
  have hbase : simplicialJoinInl L Δ[0] ≫ c' = v ≫ p := by
    simp only [c', p, ← Category.assoc, simplicialJoinInl_naturality]
  have e : (simplicialUndercategoryVertexEquiv (v ≫ p) (r.app (op ⦋0⦌) x)) = ⟨c', hbase⟩ := by
    apply (simplicialUndercategoryVertexEquiv (v ≫ p)).symm.injective
    rw [Equiv.symm_apply_apply]
    dsimp only [x]
    simp only [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp]
    congr 1
    apply (simplicialUndercategoryHomEquiv (v ≫ p) Δ[0]).injective
    apply Subtype.ext
    dsimp only [r]
    rw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Category.comp_id]
  have h' := isInfinityColimit_iff_isColimitDiagram (v ≫ p) (r.app (op ⦋0⦌) x)
  rw [e, isInfinityColimit_iff_isHInitial] at h'
  have h0 := isInfinityColimit_iff_isColimitDiagram p x
  rw [isInfinityColimit_iff_isHInitial] at h0
  have e0 : (simplicialUndercategoryVertexEquiv p x).val = c := by
    simp only [x, Equiv.apply_symm_apply]
  rw [e0] at h0
  exact h0.symm.trans (h.trans h')

end

end HigherAlgebra.Limits
