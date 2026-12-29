module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.LocallyCartesianCriterion
public import HigherToposTheory.Chapter4.RelativeInitialProductBoundary
import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryInitiality
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.SubcomplexRangePushout
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout

/-!
# Mapping spaces out of relative initial vertices

A vertex `b` of `U` is initial relative to a map `P : U ⟶ V` exactly when boundaries of simplices
with first vertex `b` can be filled over `V`. A coCartesian edge gives an example. It is a relative
initial vertex of the undercategory of its source, over the undercategory of the image of the
source.

If `b` is a relative initial vertex, then `P` induces a trivial Kan fibration from the space of maps
`b ⟶ y` to the space of maps `P b ⟶ P y`. It follows that composition with an edge `g` is an
equivalence on maps out of `b` exactly when composition with the image of `g` is an equivalence on
maps out of the image of `b`.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (boundaryFirstVertex simplicialJoinStdIso_zero_zero_inr
  suffixPointJoinBoundary_isPushout suffixPointJoinBoundaryToBoundary_ι
  suffixPointJoinBaseToBoundary_ι
  toKanHomotopyCategory isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Fibrations

private theorem isRelativeInitialVertex_of_isRelativeColimitDiagram {K C D : SSet.{u}} (p : C ⟶ D)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hf : IsRelativeColimitDiagram p f)
    {x : K ⟶ C} (hx : simplicialJoinInl K Δ[0] ≫ f = x) {y : K ⟶ D} (hy : 𝟙 K ≫ x ≫ p = y) :
    IsRelativeInitialVertex (simplicialUndercategoryChange x (𝟙 K) p hy)
      ((simplicialUndercategoryVertexEquiv x).symm ⟨f, hx⟩) := by
  subst hx
  obtain rfl : (simplicialJoinInl K Δ[0] ≫ f) ≫ p = y := (Category.id_comp _).symm.trans hy
  have h := PointwiseKanExtension.isRelativeInitial_undercategory_of_isRelativeColimitDiagram p f
    ((PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp p f).2
      ((isRelativeColimitDiagram_iff_shared p f).1 hf))
  rw [isRelativeInitial_iff_isRelativeColimit_empty, IsRelativeColimit,
    trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared,
    ← trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact h

/-- A coCartesian edge `f` is an initial vertex of the undercategory of its source `x`, relative to
the undercategory of the image of `x`. -/
theorem isRelativeInitialVertex_of_isCocartesianEdge {C D : SSet.{u}} {p : C ⟶ D}
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : HigherToposTheory.IsCocartesianEdge p f)
    {x : (Δ[0] : SSet.{u}) ⟶ C}
    (hx : simplicialJoinInl Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom ≫ f = x)
    {y : (Δ[0] : SSet.{u}) ⟶ D} (hy : 𝟙 _ ≫ x ≫ p = y) :
    IsRelativeInitialVertex (simplicialUndercategoryChange x (𝟙 _) p hy)
      ((simplicialUndercategoryVertexEquiv x).symm ⟨(simplicialJoinStdIso 0 0).hom ≫ f, hx⟩) :=
  isRelativeInitialVertex_of_isRelativeColimitDiagram p _
    ((isRelativeColimitDiagram_iff_isCocartesianEdge p f).2 hf) hx hy

/-- The join of a simplex with a point is a simplex. -/
private noncomputable abbrev pointJoinIso (n : ℕ) :
    simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ≅ Δ[n + 1] :=
  LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0

/-- The boundary of `Δ[n + 1]` is glued from `∂Δ[n] ⋆ Δ[0]` and the last face, also for `n = 0`. -/
private theorem exists_boundary_pushout (n : ℕ) :
    ∃ (α : simplicialJoin (∂Δ[n] : SSet.{u}) Δ[0] ⟶ ∂Δ[n + 1])
      (β : (Δ[n] : SSet.{u}) ⟶ ∂Δ[n + 1]),
      IsPushout (simplicialJoinInl (∂Δ[n] : SSet.{u}) Δ[0]) (boundary n).ι α β ∧
      α ≫ (boundary (n + 1)).ι =
        simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 Δ[0]) ≫ (pointJoinIso n).hom ∧
      β ≫ (boundary (n + 1)).ι = stdSimplex.δ (Fin.last (n + 1)) := by
  cases n with
  | succ n =>
    exact ⟨_, _, suffixPointJoinBoundary_isPushout n, suffixPointJoinBoundaryToBoundary_ι n,
      suffixPointJoinBaseToBoundary_ι n⟩
  | zero =>
    have h₀ : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [boundary_zero]
      exact Subcomplex.isInitialBot
    let j := simplicialJoinLeftUnitIso h₀ (Δ[0] : SSet.{u})
    let a : simplicialJoin (∂Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[1] :=
      simplicialJoinBifunctor.map ((boundary 0).ι ×ₘ 𝟙 Δ[0]) ≫ (pointJoinIso 0).hom
    let b : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (Fin.last 1)
    have ha : a = j.inv ≫ stdSimplex.δ (0 : Fin 2) := by
      rw [Iso.eq_inv_comp, simplicialJoinLeftUnitIso_hom, ← Category.assoc,
        simplicialJoinInr_naturality, Category.id_comp]
      exact simplicialJoinStdIso_zero_zero_inr
    have w : simplicialJoinInl (∂Δ[0] : SSet.{u}) Δ[0] ≫ a = (boundary 0).ι ≫ b := h₀.hom_ext _ _
    have : Mono a := by rw [ha]; infer_instance
    have : Mono (simplicialJoinInl (∂Δ[0] : SSet.{u}) Δ[0] ≫ a) := by rw [w]; infer_instance
    have ra : Subcomplex.range a = stdSimplex.face {(0 : Fin 2)}ᶜ := by
      rw [ha, Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top,
        stdSimplex.range_δ]
    have rb : Subcomplex.range b = stdSimplex.face {(1 : Fin 2)}ᶜ := stdSimplex.range_δ _
    have hsup : Subcomplex.range a ⊔ Subcomplex.range b = boundary 1 := by
      rw [ra, rb, boundary_eq_iSup]
      exact le_antisymm (sup_le (le_iSup (fun i : Fin 2 => stdSimplex.face.{u} {i}ᶜ) 0)
        (le_iSup (fun i : Fin 2 => stdSimplex.face.{u} {i}ᶜ) 1))
        (iSup_le fun i => by fin_cases i; exacts [le_sup_left, le_sup_right])
    have hinf : Subcomplex.range a ⊓ Subcomplex.range b =
        Subcomplex.range (simplicialJoinInl (∂Δ[0] : SSet.{u}) Δ[0] ≫ a) := by
      have h : Subcomplex.range (boundary.{u} 0).ι = ⊥ :=
        (Subfunctor.range_ι _).trans boundary_zero
      rw [w, ra, rb, stdSimplex.face_inter_face, Subcomplex.range_comp, h]
      exact (stdSimplex.face_empty 1).trans (by ext; simp)
    exact ⟨_, _, Subcomplex.isPushout_of_range_sup_inf ⟨w⟩ hsup hinf, Subcomplex.lift_ι _ _,
      Subcomplex.lift_ι _ _⟩

/-- If `b` is a relative initial vertex for `P`, then the map induced by `P` from the space of maps
`b ⟶ y` to the space of maps between the images is a trivial Kan fibration. -/
theorem trivialKanFibrations_fiberChange_of_isRelativeInitialVertex {U V : SSet.{u}}
    {P : U ⟶ V} {b : U _⦋0⦌}
    (hb : IsRelativeInitialVertex P b) (y : (Δ[0] : SSet.{u}) ⟶ U) {r : (Δ[0] : SSet.{u}) ⟶ V}
    (h : 𝟙 _ ≫ y ≫ P = r) :
    trivialKanFibrations (simplicialOvercategoryFiberChange y (𝟙 _) P h (SSet.const b)) := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a t} sq ↦ ?_⟩
  obtain ⟨α, β, po, hα, hβ⟩ := exists_boundary_pushout.{u} n
  let i := pointJoinIso.{u} n
  let A := simplicialOvercategoryFiberHomEquiv y (SSet.const b) _ a
  let T := simplicialOvercategoryFiberHomEquiv r (SSet.const b ≫ P) _ t
  have w : A.val ≫ P = simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 Δ[0]) ≫ T.val := by
    rw [← simplicialOvercategoryFiberHomEquiv_change_id y P h, sq.w,
      simplicialOvercategoryFiberHomEquiv_naturality]
  let s := po.desc A.val (SSet.const b) (A.property.1.trans (by
    rw [SSet.comp_const, SSet.comp_const]))
  have hs₁ : α ≫ s = A.val := po.inl_desc _ _ _
  have hs₂ : β ≫ s = SSet.const b := po.inr_desc _ _ _
  have hsP : s ≫ P = (boundary (n + 1)).ι ≫ i.inv ≫ T.val := by
    apply po.hom_ext
    · rw [← Category.assoc, hs₁, w, ← Category.assoc α, hα, Category.assoc]
      exact congrArg (simplicialJoinBifunctor.map _ ≫ ·) (Iso.hom_inv_id_assoc i T.val).symm
    · rw [← Category.assoc, hs₂, ← Category.assoc β, hβ,
        ← LeanFormalizations.Quasicategories.suffixPointJoinStdIso_base, Category.assoc]
      refine Eq.trans ?_ (congrArg (simplicialJoinInl _ _ ≫ ·)
        (Iso.hom_inv_id_assoc i T.val).symm)
      refine Eq.trans ?_ T.property.1.symm
      rw [← Category.assoc, SSet.comp_const]
  have hfirst : s.app (op ⦋0⦌) (boundaryFirstVertex n) = b := by
    have h₁ : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1))) : Δ[0] ⟶ Δ[n]) ≫ β =
        SSet.const (boundaryFirstVertex n) := by
      apply (cancel_mono (boundary (n + 1)).ι).1
      rw [Category.assoc, hβ, SSet.const_comp, SSet.const_comp]
      apply congrArg SSet.const
      apply SSet.stdSimplex.obj₀Equiv.injective
      change (Fin.last (n + 1)).succAbove 0 = 0
      rw [Fin.succAbove_last]
      rfl
    have h₂ := congrArg (· ≫ s) h₁
    rw [Category.assoc, hs₂, SSet.comp_const, SSet.const_comp] at h₂
    have h₃ := congrArg SSet.yonedaEquiv h₂
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h₃
    exact h₃.symm
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (isRelativeInitialVertex_iff_boundary P b).1 hb n ⟨hsP⟩ hfirst
  have hJ : simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ i.hom ≫ l =
      A.val := by
    rw [← Category.assoc, ← hα, Category.assoc, hl₁, hs₁]
  let L := (simplicialOvercategoryFiberHomEquiv y (SSet.const b) (Δ[n] : SSet.{u})).symm
    ⟨i.hom ≫ l, by
      have hbase := LeanFormalizations.Quasicategories.suffixPointJoinStdIso_base.{u} n
      rw [← hβ] at hbase
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ l) hbase).trans ?_)
      rw [Category.assoc, hl₁, hs₂, SSet.comp_const], by
      have h₁ := simplicialJoinInr_naturality (boundary.{u} n).ι (𝟙 (Δ[0] : SSet.{u}))
      rw [Category.id_comp] at h₁
      rw [← h₁, Category.assoc, hJ]
      exact A.property.2⟩
  refine CommSq.HasLift.mk' ⟨L, ?_, ?_⟩
  · apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryFiberHomEquiv_naturality]
    dsimp only [L]
    rw [Equiv.apply_symm_apply]
    exact hJ
  · apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryFiberHomEquiv_change_id]
    dsimp only [L]
    rw [Equiv.apply_symm_apply, Category.assoc, hl₂, Iso.hom_inv_id_assoc]

private theorem isIso_of_trivialKan {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y}
    (hf : trivialKanFibrations f) : IsIso (toKanHomotopyCategory.map f) := by
  rw [isIso_toKanHomotopyCategory_map_iff_of_kan]
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hf

/-- Let `b` be a relative initial vertex for `P`. Composition with an edge `g` is an equivalence on
maps out of `b` exactly when composition with the image of `g` is an equivalence on maps out of the
image of `b`. -/
theorem hasSimplicialHomotopyInverse_fiberSquareTop_iff {U V : SSet.{u}}
    [U.Quasicategory] [V.Quasicategory]
    {P : U ⟶ V} {b : U _⦋0⦌} (hb : IsRelativeInitialVertex P b) (g : (Δ[1] : SSet.{u}) ⟶ U) :
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
        (cartesianEdgeFiberSquareTop g (SSet.const b)) ↔
      LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
        (cartesianEdgeFiberSquareTop (g ≫ P) (SSet.const b ≫ P)) := by
  have K {K X : SSet.{u}} [X.Quasicategory] (q : K ⟶ X) (x : (Δ[0] : SSet.{u}) ⟶ X) :
      (simplicialOvercategoryFiber q x).KanComplex := kanComplex_simplicialOvercategoryFiber q x
  let F := toKanHomotopyCategory.{u}
  let x : (Δ[0] : SSet.{u}) ⟶ U := SSet.const b
  have hδ : LeanFormalizations.Quasicategories.leftAnodyneExtensions
      (SSet.stdSimplex.δ.{u} (1 : Fin 2)) :=
    (isLeftAnodyne_iff_leftAnodyneExtensions _).1 isLeftAnodyne_stdSimplex_δ_one
  -- The restriction to the source of the edge is a trivial fibration, upstairs and downstairs.
  have sq₁ := restrictionFiberSquare_commSq (SSet.stdSimplex.δ (1 : Fin 2)) P g x
  have sq₀ := restrictionFiberSquare_commSq (SSet.stdSimplex.δ (0 : Fin 2)) P g x
  have t₁ : IsIso (F.map (restrictionFiberSquareTop (SSet.stdSimplex.δ (1 : Fin 2)) g x)) :=
    isIso_of_trivialKan
      (trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne _ hδ g x)
  have b₁ : IsIso (F.map (restrictionFiberSquareBottom (SSet.stdSimplex.δ (1 : Fin 2)) P g x)) :=
    isIso_of_trivialKan
      (trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne _ hδ (g ≫ P) (x ≫ P))
  have r₁ : IsIso (F.map (restrictionFiberSquareRight (SSet.stdSimplex.δ (1 : Fin 2)) P g x)) :=
    isIso_of_trivialKan (trivialKanFibrations_fiberChange_of_isRelativeInitialVertex hb _ _)
  have r₀ : IsIso (F.map (restrictionFiberSquareRight (SSet.stdSimplex.δ (0 : Fin 2)) P g x)) :=
    isIso_of_trivialKan (trivialKanFibrations_fiberChange_of_isRelativeInitialVertex hb _ _)
  have w₁ := congrArg F.map sq₁.w
  have w₀ := congrArg F.map sq₀.w
  rw [Functor.map_comp, Functor.map_comp] at w₁ w₀
  have l : IsIso (F.map (restrictionFiberSquareLeft P g x)) := by
    rw [← isIso_comp_right_iff _
      (F.map (restrictionFiberSquareBottom (SSet.stdSimplex.δ (1 : Fin 2)) P g x)), ← w₁]
    infer_instance
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_toKanHomotopyCategory_map_iff_of_kan]
  change IsIso (F.map (restrictionFiberSquareTop (SSet.stdSimplex.δ (0 : Fin 2)) g x)) ↔
    IsIso (F.map (restrictionFiberSquareBottom (SSet.stdSimplex.δ (0 : Fin 2)) P g x))
  rw [← isIso_comp_right_iff _
    (F.map (restrictionFiberSquareRight (SSet.stdSimplex.δ (0 : Fin 2)) P g x)), w₀,
    isIso_comp_left_iff]

end HigherAlgebra.Fibrations
