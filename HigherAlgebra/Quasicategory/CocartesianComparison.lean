module

public import HigherAlgebra.Quasicategory.CocartesianExponentials
public import HigherAlgebra.Quasicategory.CocartesianLifts
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherAlgebra.Quasicategory.MapsOverFamilies
import all HigherAlgebra.Quasicategory.MapsOverColocalization
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherAlgebra.Quasicategory.ColocalizingTransformation

/-! # Comparison of pointwise coCartesian lifts -/

open CategoryTheory HigherToposTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint uncurry_functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

private theorem uncurry_diagramPoint {A X : SSet.{u}} (b : A ⟶ X) :
    uncurry (functionSpaceDiagramPoint b) = fst A Δ[0] ≫ b := by
  calc
    uncurry (functionSpaceDiagramPoint b) =
        uncurry ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
          functionSpaceDiagramPoint b) := by
      rw [stdSimplex.isTerminalObj₀.hom_ext
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[0] : SSet.{u})), Category.id_comp]
    _ = _ := by rw [uncurry_functionSpaceDiagramPoint]

private theorem curry_cylinder_face {A X : SSet.{u}} (j : Fin 2)
    (e : A ⊗ Δ[1] ⟶ X) :
    stdSimplex.δ j.rev ≫ curry e =
      functionSpaceDiagramPoint (lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ e) := by
  have hd : (stdSimplex.δ j.rev : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm j) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]; fin_cases j <;> rfl
  apply uncurry_injective
  rw [hd, uncurry_natural_left, uncurry_curry, uncurry_diagramPoint, ← Category.assoc]
  refine congrArg (· ≫ e) ?_
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private noncomputable def curryCocartesianCylinder {A X : SSet.{u}} {b c : A ⟶ X}
    (H : SSet.Homotopy b c) :
    Edge (SSet.yonedaEquiv (functionSpaceDiagramPoint b))
      (SSet.yonedaEquiv (functionSpaceDiagramPoint c)) := by
  refine Edge.mk (SSet.yonedaEquiv (curry H.h)) ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2).rev ≫ curry H.h) = _
    rw [curry_cylinder_face 0, show lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      H.h = b from H.h₀]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2).rev ≫ curry H.h) = _
    rw [curry_cylinder_face 1, show lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      H.h = c from H.h₁]

private theorem curry_reassociated_face {P T X : SSet.{u}} (j : Fin 2)
    (V : (P ⊗ T) ⊗ Δ[1] ⟶ X) :
    lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      curry ((α_ P T Δ[1]).inv ≫ V) =
    curry (lift (𝟙 (P ⊗ T)) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ V) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
  refine congrArg (· ≫ V) ?_
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp [SSet.comp_const]

private theorem eval_curry_reassociated {P T X : SSet.{u}}
    (d : (Δ[1] : SSet.{u}) ⟶ (ihom (P ⊗ T)).obj X) (v : P _⦋0⦌) (t : T _⦋0⦌) :
    lift (SSet.const t) (𝟙 _) ≫ curry ((α_ P T Δ[1]).inv ≫ uncurry d) ≫ evalAtVertex v X =
      d ≫ evalAtVertex (K := P ⊗ T) (v, t) X := by
  rw [comp_evalAtVertex (K := P ⊗ T) (v, t) d, comp_evalAtVertex, uncurry_curry]
  simp only [← Category.assoc]
  refine congrArg (· ≫ uncurry d) ?_
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
      symm
      exact SSet.const_comp _ _
    · simp [SSet.comp_const]
      symm
      exact SSet.const_comp _ _
  · simp

/-- Parallel pointwise coCartesian lifts of a common base cylinder have homotopic targets over
    the base. The predicate on maps need only hold on the two endpoint families. -/
public theorem areHomotopic_of_cocartesian_lifts
    {P X S T : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    {a : P ⟶ S} {p : X ⟶ S} (hp : IsCocartesianFibration p) {Q : (P ⟶ X) → Prop}
    {f g : T ⟶ (mapsOverSubcomplex a p Q : SSet.{u})}
    {b : P ⊗ T ⟶ X}
    (H : SSet.Homotopy b (uncurry (f ≫ mapsOverInclusion a p Q)))
    (K : SSet.Homotopy b (uncurry (g ≫ mapsOverInclusion a p Q)))
    (w : H.h ≫ p = K.h ≫ p)
    (hH : ∀ x : (P ⊗ T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H.h))
    (hK : ∀ x : (P ⊗ T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ K.h)) :
    AreHomotopic f g := by
  let J := mapsOverInclusion a p Q
  let F := uncurry (f ≫ J)
  let G := uncurry (g ≫ J)
  let q := (ihom (P ⊗ T)).map p
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : InnerFibration q :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1
      (isCocartesianFibration_ihom_map hp _)).1
  let : ((ihom (P ⊗ T)).obj S).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (P ⊗ T)).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (mapsOverSubcomplex a p Q : SSet.{u}).Quasicategory := quasicategory_mapsOverSubcomplex a p Q
  let e := curryCocartesianCylinder H
  let e' := curryCocartesianCylinder K
  have he : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) := by
    change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h)))
    rw [Equiv.symm_apply_apply]
    refine (isCocartesianEdge_ihom_map_iff hp _ _).2 fun x ↦ ?_
    rw [comp_evalAtVertex, uncurry_curry]
    exact hH x
  have he' : IsCocartesianEdge q (SSet.yonedaEquiv.symm e'.edge) := by
    change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry K.h)))
    rw [Equiv.symm_apply_apply]
    refine (isCocartesianEdge_ihom_map_iff hp _ _).2 fun x ↦ ?_
    rw [comp_evalAtVertex, uncurry_curry]
    exact hK x
  have heq : q.app _ e.edge = q.app _ e'.edge := by
    change q.app _ (SSet.yonedaEquiv (curry H.h)) = q.app _ (SSet.yonedaEquiv (curry K.h))
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← curry_natural_right,
      ← curry_natural_right, w]
  obtain ⟨k, hkInv, _, hk⟩ := exists_invStruct_of_isCocartesianEdge e e' he he' heq
  let d := SSet.yonedaEquiv.symm k.edge
  let V := uncurry d
  let R := (α_ P T Δ[1]).inv ≫ V
  have hd : d ≫ q = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint F ≫ q := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm k.edge ≫ q) = _
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hk, stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_comp]
  have hVp : V ≫ p = fst _ _ ≫ F ≫ p := by
    change uncurry d ≫ p = _
    rw [← uncurry_natural_right, hd, ← Category.assoc, uncurry_natural_right,
      uncurry_natural_left, uncurry_diagramPoint, Category.assoc, Category.assoc (fst _ _),
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have face (j : Fin 2) (Y : P ⊗ T ⟶ X)
      (h : ((ihom (P ⊗ T)).obj X).δ j.rev k.edge = SSet.yonedaEquiv (functionSpaceDiagramPoint Y)) :
      lift (𝟙 (P ⊗ T)) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ V = Y := by
    apply (functionSpaceVertexEquiv (P ⊗ T) X).injective
    apply SSet.yonedaEquiv.symm.injective
    change functionSpaceDiagramPoint _ = functionSpaceDiagramPoint Y
    rw [← curry_cylinder_face]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp]
    unfold V d
    rw [curry_uncurry, Equiv.apply_symm_apply, h]
  have h₀ : ι₀ ≫ curry R = f ≫ mapsOverInclusion a p Q := by
    exact (curry_reassociated_face 0 V).trans
      ((congrArg curry (face 0 F k.src_eq)).trans (curry_uncurry _))
  have h₁ : ι₁ ≫ curry R = g ≫ mapsOverInclusion a p Q := by
    exact (curry_reassociated_face 1 V).trans
      ((congrArg curry (face 1 G k.tgt_eq)).trans (curry_uncurry _))
  have hR : curry R ≫ (ihom P).map p =
      stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a := by
    have hF := (exists_comp_mapsOverInclusion_iff (a := a) (p := p) (Q := Q) F).1
      ⟨f, (curry_uncurry _).symm⟩
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_diagramPoint]
    unfold R
    rw [Category.assoc, hVp, hF.1]
    simp
  obtain ⟨L, hL⟩ := exists_comp_mapsOverInclusion (Q := Q) (curry R) hR fun t ↦
    (eq_ι_app t).elim (prop_app h₀) (prop_app h₁)
  let η : SSet.Homotopy f g := homotopyOfCylinder L
    (by rw [← cancel_mono (mapsOverInclusion a p Q), Category.assoc, hL, h₀])
    (by rw [← cancel_mono (mapsOverInclusion a p Q), Category.assoc, hL, h₁])
  apply SliceClassification.areHomotopic_of_homotopy η
  intro t
  apply isIso_homMk_mapsOverSubcomplex
  intro v
  have hkv := (isIso_homMk_iff_nonempty_invStruct (k.map (evalAtVertex (K := P ⊗ T) (v,t) X))).2
    (hkInv.map fun i ↦ i.map _)
  refine isIso_homMk_of_edge_eq ?_ hkv
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc]
  change d ≫ _ = _ ≫ L ≫ mapsOverInclusion a p Q ≫ evalAtVertex v X
  rw [← Category.assoc L, hL]
  exact (eval_curry_reassociated d v t).symm

end HigherAlgebra.Quasicategory
