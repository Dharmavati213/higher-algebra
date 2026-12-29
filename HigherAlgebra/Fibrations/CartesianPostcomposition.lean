module

public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherToposTheory.Chapter6.CartesianConeTransport
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.RightExactInitialVertices
-- `rightMappingSpacePostcompose` is not exposed and has no public lemma that unfolds it. We need
-- that it is the section over the edge, followed by restriction to the target.
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Composition with Cartesian edges

Let `p : X ⟶ S` be an inner fibration of quasicategories, `e : y ⟶ z` a `p`-Cartesian edge and `x`
an object of `X`. The square of mapping spaces formed by composition with `e` and with `p e` is
homotopy Cartesian. So composition with `e` is an equivalence on maps out of `x` as soon as
composition with `p e` is an equivalence on maps out of `p x`. This holds for example if `p x` is
initial.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HomotopicalAlgebra (Fibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse coneFiberRestrictTo
  coneFiberRestrictTo_fst coneFiberRestrictTo_snd isIso_toKanHomotopyCategory_map_iff_of_kan
  leftJoinExtensionsRestrictTo rightMappingSpaceOverEdgeSection
  rightMappingSpaceOverEdgeSection_comp rightMappingSpaceOverEdgeToSource
  rightMappingSpaceOverEdgeToTarget rightMappingSpacePostcompose toKanHomotopyCategory)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Fibrations

/-- Restriction of cones along `k` agrees for the two models of the overcategory. -/
private theorem fiberRestrict_comp_isoShared {K L X : SSet.{u}} (k : K ⟶ L) {r : L ⟶ X} {s : K ⟶ X}
    (hk : k ≫ r = s) (x : X _⦋0⦌) :
    simplicialOvercategoryFiberRestrict k hk (SSet.const x) ≫
        (simplicialOvercategoryPullbackIsoShared s (SSet.const x)).hom =
      (simplicialOvercategoryPullbackIsoShared r (SSet.const x)).hom ≫
        coneFiberRestrictTo k hk x := by
  subst hk
  apply pullback.hom_ext
  · simp only [Category.assoc, simplicialOvercategoryPullbackIsoShared_hom_fst,
      simplicialOvercategoryFiberRestrict_fst_assoc, coneFiberRestrictTo_fst]
    rw [← Category.assoc _ _ (leftJoinExtensionsRestrictTo k rfl),
      simplicialOvercategoryPullbackIsoShared_hom_fst, Category.assoc,
      simplicialOvercategoryRestrict_isoShared]
    simp only [leftJoinExtensionsRestrictTo, eqToHom_refl, Category.comp_id]
  · simp only [Category.assoc, simplicialOvercategoryPullbackIsoShared_hom_snd,
      simplicialOvercategoryFiberRestrict_snd, coneFiberRestrictTo_snd]

variable {X S : SSet.{u}} [X.Quasicategory]

/-- Composition with an edge `e` is an equivalence on maps out of `x` exactly when restriction to
the target of `e` is an equivalence on the cones over `e` with vertex `x`. -/
private theorem isIso_postcompose_iff_hasSimplicialHomotopyInverse_fiberSquareTop
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : Edge y z) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e)) ↔
      HasSimplicialHomotopyInverse
        (cartesianEdgeFiberSquareTop (SSet.yonedaEquiv.symm e.edge) (SSet.const x)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  have hz : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const z :=
    e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)
  let i := simplicialOvercategoryFiberCongr hz (rfl : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) = _)
  have hi : cartesianEdgeFiberSquareTop f (SSet.const x) ≫ i.hom =
      simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) hz (SSet.const x) := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom, cartesianEdgeFiberSquareTop,
      simplicialOvercategoryFiberHomEquiv_restrict_self,
      simplicialOvercategoryFiberHomEquiv_restrict_self]
  let a : simplicialOvercategoryFiber f (SSet.const x) ≅
      LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge x e :=
    simplicialOvercategoryPullbackIsoShared f (SSet.const x)
  let b : simplicialOvercategoryFiber (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const x) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace x z :=
    simplicialOvercategoryPullbackIsoShared (SSet.const z) (SSet.const x)
  have hab : cartesianEdgeFiberSquareTop f (SSet.const x) ≫ i.hom ≫ b.hom =
      a.hom ≫ rightMappingSpaceOverEdgeToTarget x e := by
    rw [reassoc_of% hi,
      LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    exact fiberRestrict_comp_isoShared _ hz x
  have hs : IsIso (toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToSource x e)) :=
    LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (SSet.categoricalEquivalence_of_rlp_monomorphisms
        (LeanFormalizations.Quasicategories.rlp_rightMappingSpaceOverEdgeToSource x e))
  have hsec : IsIso (toKanHomotopyCategory.map (rightMappingSpaceOverEdgeSection x e)) := by
    rw [← isIso_comp_right_iff _
      (toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToSource x e)), ← Functor.map_comp,
      rightMappingSpaceOverEdgeSection_comp, CategoryTheory.Functor.map_id]
    infer_instance
  have := kanComplex_simplicialOvercategoryFiber f (SSet.const (X := (Δ[0] : SSet.{u})) x)
  have := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ f)
    (SSet.const (X := (Δ[0] : SSet.{u})) x)
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, rightMappingSpacePostcompose, Functor.map_comp,
    isIso_comp_left_iff]
  have h₁ := isIso_comp_left_iff (toKanHomotopyCategory.map a.hom)
    (toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToTarget x e))
  have h₂ := isIso_comp_right_iff (toKanHomotopyCategory.map
    (cartesianEdgeFiberSquareTop f (SSet.const x))) (toKanHomotopyCategory.map (i.hom ≫ b.hom))
  rw [← Functor.map_comp, hab, Functor.map_comp] at h₂
  exact h₁.symm.trans h₂

/-- Let `e` be a Cartesian edge for an inner fibration `p`. If composition with `p e` is an
equivalence on maps out of `p x`, then composition with `e` is an equivalence on maps out of `x`. -/
theorem isIso_postcompose_of_isCartesianEdge [S.Quasicategory] (p : X ⟶ S) [InnerFibration p]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : Edge y z)
    (he : IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge))
    (hx : IsIso (toKanHomotopyCategory.map
      (rightMappingSpacePostcompose (p.app (op ⦋0⦌) x) (e.map p)))) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  let c : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let r := cartesianEdgeFiberSquareRight p f c
  let b := cartesianEdgeFiberSquareBottom p f c
  have hf : f ≫ p = SSet.yonedaEquiv.symm (e.map p).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hb : HasSimplicialHomotopyInverse b := by
    rw [isIso_postcompose_iff_hasSimplicialHomotopyInverse_fiberSquareTop, ← hf,
      ← SSet.const_comp] at hx
    exact hx
  rw [isIso_postcompose_iff_hasSimplicialHomotopyInverse_fiberSquareTop]
  have h := (isPCartesianEdge_iff_isHomotopyCartesian_cartesianEdgeFiberSquare p f).1 he c
  have := kanComplex_simplicialOvercategoryFiber f c
  have := kanComplex_simplicialOvercategoryFiber (f ≫ p) (c ≫ p)
  have := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ f) c
  have := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (c ≫ p)
  have : Fibration r := fibration_cartesianEdgeFiberSquareRight p f c
  have hg := (isHomotopyCartesian_iff_of_fibration h.toCommSq).1 h
  -- The lower map of the square is a trivial fibration, hence so is its base change.
  have ht : trivialKanFibrations b := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) rfl _)) hb
  have hfst := CartesianConeTransport.hasSimplicialHomotopyInverse_of_trivialKanFibrations
    (trivialKanFibrations.pullback_fst r b ht)
  have : Fibration (pullback.snd r b) :=
    LeanFormalizations.Quasicategories.kanFibration_pullback_snd r b
  have : (pullback r b).KanComplex :=
    HomotopicalAlgebra.isFibrant_of_fibration (pullback.snd r b)
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hg hfst ⊢
  change IsIso (toKanHomotopyCategory.map (cartesianEdgeFiberSquareTop f c))
  rw [← pullback.lift_fst (cartesianEdgeFiberSquareTop f c) _ h.w, Functor.map_comp]
  infer_instance

/-- Let `e` be a Cartesian edge for an inner fibration `p`, and let `p x` be initial. Then
composition with `e` is an equivalence on maps out of `x`. -/
theorem isIso_postcompose_of_isCartesianEdge_of_isInitial [S.Quasicategory] (p : X ⟶ S)
    [InnerFibration p] (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : Edge y z)
    (he : IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge))
    (hx : LeanFormalizations.Quasicategories.IsInitial S (p.app (op ⦋0⦌) x)) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e)) := by
  refine isIso_postcompose_of_isCartesianEdge p x e he ?_
  have h (s : S _⦋0⦌) : IsIso (toKanHomotopyCategory.map
      (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace
        (p.app (op ⦋0⦌) x) s))) :=
    LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (SSet.categoricalEquivalence_of_rlp_monomorphisms
        ((LeanFormalizations.Quasicategories.isInitial_iff_rlp_monomorphisms_rightMappingSpace
          _).1 hx s))
  have := h (p.app (op ⦋0⦌) z)
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map
    (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace
        (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) z)))),
    ← Functor.map_comp, terminal.comp_from]
  exact h _

end HigherAlgebra.Fibrations
