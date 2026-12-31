module

public import HigherAlgebra.AdjointableDiagrams.CartesianCylinder
public import HigherAlgebra.Quasicategories.UniversalArrows
import HigherAlgebra.CategoryTheory.UniversalArrows
import HigherAlgebra.Quasicategory.CocartesianEdgeUnique
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# CoCartesian edges of the Cartesian cylinder

Let `g : C ⟶ D` be a functor of ∞-categories. An edge of the Cartesian cylinder of `g` over the
interval is an edge `u : d ⟶ g(c)` of `D`. We show that the cylinder is a coCartesian fibration over
the interval if and only if `g` has a left adjoint, and that in this case the edge is coCartesian if
and only if `u` is a universal arrow from `d` to `g`.

For a square of ∞-categories that commutes strictly, this gives a description of left adjointable
squares by the map between the two cylinders (`leftAdjointable_iff_of_comp_eq`). The theorem
`HigherToposTheory.isLeftAdjointable_correspondence_iff_preservesCocartesian` is a similar statement
for arbitrary Cartesian and coCartesian fibrations over the interval. There the square is the one
that is constructed from a map of such fibrations. Here the square is given and commutes by an
equality, and the existence of the left adjoints is part of the equivalence.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsQuasicategoryLeftAdjoint)
open HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams.CartesianCylinder

noncomputable section

variable {C D : SSet.{u}} {g : C ⟶ D}

/-! ### Labels along a chosen fiber -/

section Label

variable {Y F : SSet.{u}} {p : Y ⟶ Δ[1]} {j : F ⟶ Y} {t : F ⟶ Δ[0]}

/-- The map to `C` on a chosen fiber over `1` that belongs to a map to the cylinder. -/
def label (sq : IsPullback j t p one) (f : Y ⟶ cylinder g) (hf : f ≫ projection g = p) : F ⟶ C :=
  sq.isoPullback.hom ≫ fiberMap f hf ≫ toLabel g

private theorem fiber_fst (sq : IsPullback j t p one) (f : Y ⟶ cylinder g)
    (hf : f ≫ projection g = p) :
    (sq.isoPullback.hom ≫ fiberMap f hf) ≫ pullback.fst _ _ = j ≫ f := by
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc, IsPullback.isoPullback_hom_fst]

/-- The label of a map to the cylinder is compatible with the projection to `D`. -/
theorem label_comp (sq : IsPullback j t p one) (f : Y ⟶ cylinder g) (hf : f ≫ projection g = p) :
    label sq f hf ≫ g = j ≫ f ≫ toBase g := by
  rw [label, Category.assoc, Category.assoc, toLabel_comp, ← Category.assoc, ← Category.assoc,
    fiber_fst, Category.assoc]

/-- Maps to the cylinder are determined by their maps to `D` and their labels. -/
theorem hom_ext_label (sq : IsPullback j t p one) {f f' : Y ⟶ cylinder g}
    (hf : f ≫ projection g = p) (hf' : f' ≫ projection g = p) (h₀ : f ≫ toBase g = f' ≫ toBase g)
    (h₁ : label sq f hf = label sq f' hf') : f = f' :=
  hom_ext hf hf' h₀ ((cancel_epi sq.isoPullback.hom).1 h₁)

/-- A map to `D` and a compatible label give a map to the cylinder. -/
theorem exists_hom_label (sq : IsPullback j t p one) (b : Y ⟶ D) (l : F ⟶ C)
    (h : l ≫ g = j ≫ b) :
    ∃ (f : Y ⟶ cylinder g) (hf : f ≫ projection g = p), f ≫ toBase g = b ∧ label sq f hf = l := by
  obtain ⟨f, hf, h₀, h₁⟩ := exists_hom (p := p) b (sq.isoPullback.inv ≫ l) (by
    rw [Category.assoc, h, ← Category.assoc, IsPullback.isoPullback_inv_fst])
  exact ⟨f, hf, h₀, by rw [label, h₁, Iso.hom_inv_id_assoc]⟩

/-- Labels are compatible with composition. -/
theorem comp_label (sq : IsPullback j t p one) {Y' F' : SSet.{u}} {p' : Y' ⟶ Δ[1]} {j' : F' ⟶ Y'}
    {t' : F' ⟶ Δ[0]} (sq' : IsPullback j' t' p' one) (a : Y' ⟶ Y) (a₁ : F' ⟶ F)
    (h : a₁ ≫ j = j' ≫ a) (f : Y ⟶ cylinder g) (hf : f ≫ projection g = p)
    (hf' : (a ≫ f) ≫ projection g = p') :
    label sq' (a ≫ f) hf' = a₁ ≫ label sq f hf := by
  have e : sq'.isoPullback.hom ≫ fiberMap (a ≫ f) hf' =
      a₁ ≫ sq.isoPullback.hom ≫ fiberMap f hf := ?_
  · rw [label, label, ← Category.assoc, e, Category.assoc, Category.assoc]
  apply pullback.hom_ext
  · rw [fiber_fst, Category.assoc a₁, fiber_fst, ← Category.assoc, ← Category.assoc, h]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A map to the cylinder over the constant map `0` is determined by its map to `D`. -/
theorem hom_ext_zero {f f' : Y ⟶ cylinder g}
    (hf : f ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (hf' : f' ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (h₀ : f ≫ toBase g = f' ≫ toBase g) : f = f' := by
  refine hom_ext hf hf' h₀ ?_
  ext n x
  have h := congr_arg (fun k ↦ k.app n x) (pullback.condition
    (f := (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Y ⟶ Δ[1])) (g := one))
  exact absurd (show (0 : Fin 2) = 1 from congrArg (fun s ↦ stdSimplex.asOrderHom s 0) h)
    (by decide)

end Label

/-! ### Three fibers -/

/-- The constant map `1` has the whole source as fiber. -/
theorem isPullback_const (Y : SSet.{u}) :
    IsPullback (𝟙 Y) (stdSimplex.isTerminalObj₀.from Y)
      (SSet.const (stdSimplex.obj₀Equiv.symm 1)) one :=
  ⟨⟨by rw [Category.id_comp, SSet.comp_const]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst)
    (fun s ↦ Category.comp_id _) (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun s m h _ ↦ (Category.comp_id _).symm.trans h⟩⟩

/-- The fiber of the interval. -/
theorem isPullback_id : IsPullback (stdSimplex.δ 0) (𝟙 _) (𝟙 (Δ[1] : SSet.{u})) one :=
  IsPullback.of_vert_isIso ⟨by
    rw [Category.comp_id, Category.id_comp, SSet.stdSimplex.δ_zero_eq_const]⟩

/-- The fiber of the 2-simplex along the map that sends `1` and `2` to `1`. -/
theorem isPullback_σ : IsPullback (stdSimplex.δ 0) (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.σ 1 : (Δ[2] : SSet.{u}) ⟶ Δ[1]) one := by
  refine IsPullback.mk' ?_ (fun _ a b h _ ↦ (cancel_mono (stdSimplex.δ 0)).1 h) fun A a b h ↦
    ⟨a ≫ stdSimplex.σ 0, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  · ext n x
    refine stdSimplex.ext _ _ fun i ↦ ?_
    change (1 : Fin 2).predAbove ((0 : Fin 3).succAbove (stdSimplex.asOrderHom x i)) = 1
    generalize stdSimplex.asOrderHom x i = k
    revert k
    decide
  · ext n x
    have h' := congr_arg (fun k ↦ k.app n x) h
    refine stdSimplex.ext _ _ fun i ↦ ?_
    have hi : (1 : Fin 2).predAbove (stdSimplex.asOrderHom (a.app n x) i) = 1 :=
      congrArg (fun s ↦ stdSimplex.asOrderHom s i) h'
    change (0 : Fin 3).succAbove ((0 : Fin 2).predAbove (stdSimplex.asOrderHom (a.app n x) i)) =
      stdSimplex.asOrderHom (a.app n x) i
    generalize stdSimplex.asOrderHom (a.app n x) i = k at hi ⊢
    revert k
    decide

/-! ### Edges over the interval -/

/-- The edge `e` of the cylinder lies over the interval and belongs to the edge `u : d ⟶ g(c)`. -/
structure IsCrossEdge (e : (Δ[1] : SSet.{u}) ⟶ cylinder g) {d : D _⦋0⦌} {c : C _⦋0⦌}
    (u : Edge d (g.app _ c)) : Prop where
  /-- The edge lies over the interval. -/
  over : e ≫ projection g = 𝟙 _
  /-- Its image in `D` is `u`. -/
  base : e ≫ toBase g = SSet.yonedaEquiv.symm u.edge
  /-- Its target has the label `c`. -/
  label_eq : label isPullback_id e over = SSet.yonedaEquiv.symm c

/-- Every edge `d ⟶ g(c)` gives an edge of the cylinder over the interval. -/
theorem exists_isCrossEdge {d : D _⦋0⦌} {c : C _⦋0⦌} (u : Edge d (g.app _ c)) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ cylinder g, IsCrossEdge e u := by
  obtain ⟨e, he, h₀, h₁⟩ := exists_hom_label isPullback_id (g := g) (SSet.yonedaEquiv.symm u.edge)
    (SSet.yonedaEquiv.symm c) (by rw [u.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp])
  exact ⟨e, he, h₀, h₁⟩

/-- Every edge of the cylinder over the interval comes from an edge `d ⟶ g(c)`. -/
theorem exists_isCrossEdge_of_over (e : (Δ[1] : SSet.{u}) ⟶ cylinder g)
    (he : e ≫ projection g = 𝟙 _) :
    ∃ (d : D _⦋0⦌) (c : C _⦋0⦌) (u : Edge d (g.app _ c)), IsCrossEdge e u := by
  let c := SSet.yonedaEquiv (label isPullback_id e he)
  have hc : SSet.yonedaEquiv.symm c = label isPullback_id e he := Equiv.symm_apply_apply _ _
  let d := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e ≫ toBase g)
  refine ⟨d, c, Edge.mk (SSet.yonedaEquiv (e ≫ toBase g)) ?_ ?_, he,
    (Equiv.symm_apply_apply _ _).symm, hc.symm⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← label_comp isPullback_id e he, ← hc,
      SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]

section CrossEdge

variable {e e' : (Δ[1] : SSet.{u}) ⟶ cylinder g} {d : D _⦋0⦌} {c c' : C _⦋0⦌}
  {u : Edge d (g.app _ c)} {u' : Edge d (g.app _ c')}

/-- An edge of the cylinder over the interval is determined by the edge `d ⟶ g(c)`. -/
theorem IsCrossEdge.eq (h : IsCrossEdge e u) (h' : IsCrossEdge e' u) : e = e' :=
  hom_ext_label isPullback_id h.over h'.over (h.base.trans h'.base.symm)
    (h.label_eq.trans h'.label_eq.symm)

/-- Two edges that belong to edges of `D` with the same source have the same source. -/
theorem IsCrossEdge.source_eq (h : IsCrossEdge e u) (h' : IsCrossEdge e' u') :
    stdSimplex.δ 1 ≫ e = stdSimplex.δ 1 ≫ e' := by
  have hs {e : (Δ[1] : SSet.{u}) ⟶ cylinder g} (he : e ≫ projection g = 𝟙 _) :
      (stdSimplex.δ 1 ≫ e) ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [Category.assoc, he, Category.comp_id, SSet.stdSimplex.δ_one_eq_const]
  refine hom_ext_zero (hs h.over) (hs h'.over) ?_
  rw [Category.assoc, Category.assoc, h.base, h'.base, u.δ_one_yonedaEquiv_symm,
    u'.δ_one_yonedaEquiv_symm]

private theorem δ_σ₂ : stdSimplex.δ 2 ≫ (stdSimplex.σ 1 : (Δ[2] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
  (stdSimplex.map_comp _ _).symm.trans ((congrArg stdSimplex.map
    (SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 2)))).trans (stdSimplex.map_id _))

private theorem δ_σ₁ : stdSimplex.δ 1 ≫ (stdSimplex.σ 1 : (Δ[2] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
  (stdSimplex.map_comp _ _).symm.trans ((congrArg stdSimplex.map
    (SimplexCategory.δ_comp_σ_self (i := (1 : Fin 2)))).trans (stdSimplex.map_id _))

/-- A 2-simplex of the cylinder over the map that sends `1` and `2` to `1` gives an edge of `C`. -/
private theorem exists_edge_of_triangle {T : (Δ[2] : SSet.{u}) ⟶ cylinder g}
    (hT : T ≫ projection g = stdSimplex.σ 1) (h : IsCrossEdge (stdSimplex.δ 2 ≫ T) u)
    (h' : IsCrossEdge (stdSimplex.δ 1 ≫ T) u') :
    ∃ k : Edge c c', Nonempty (Edge.CompStruct u (k.map g) u') ∧
      label isPullback_σ T hT = SSet.yonedaEquiv.symm k.edge := by
  have h₁ := comp_label isPullback_σ isPullback_id (stdSimplex.δ 2) (stdSimplex.δ 1)
    (stdSimplex.δ_comp_δ (i := 0) (j := 1) (by decide)).symm T hT h.over
  have h₂ := comp_label isPullback_σ isPullback_id (stdSimplex.δ 1) (stdSimplex.δ 0)
    (stdSimplex.δ_comp_δ (i := 0) (j := 0) (by decide)).symm T hT h'.over
  rw [h.label_eq] at h₁
  rw [h'.label_eq] at h₂
  let k : Edge c c' := Edge.mk (SSet.yonedaEquiv (label isPullback_σ T hT))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← h₁, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← h₂, Equiv.apply_symm_apply])
  refine ⟨k, ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (T ≫ toBase g)) ?_ ?_ ?_⟩,
    (Equiv.symm_apply_apply _ _).symm⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h.base, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← label_comp isPullback_σ T hT, SSet.yonedaEquiv_comp]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h'.base, Equiv.apply_symm_apply]

/-- A 2-simplex of `D` whose last edge is the image of an edge of `C` lifts to the cylinder. -/
private theorem exists_triangle_of_edge {k : Edge c c'} (s : Edge.CompStruct u (k.map g) u') :
    ∃ (T : (Δ[2] : SSet.{u}) ⟶ cylinder g) (hT : T ≫ projection g = stdSimplex.σ 1),
      IsCrossEdge (stdSimplex.δ 2 ≫ T) u ∧ IsCrossEdge (stdSimplex.δ 1 ≫ T) u' ∧
      label isPullback_σ T hT = SSet.yonedaEquiv.symm k.edge := by
  obtain ⟨T, hT, hb, hl⟩ := exists_hom_label isPullback_σ (g := g)
    (SSet.yonedaEquiv.symm s.simplex) (SSet.yonedaEquiv.symm k.edge) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀, SSet.yonedaEquiv_symm_comp]
      rfl)
  have h₂ : (stdSimplex.δ 2 ≫ T) ≫ projection g = 𝟙 _ := by rw [Category.assoc, hT, δ_σ₂]
  have h₁ : (stdSimplex.δ 1 ≫ T) ≫ projection g = 𝟙 _ := by rw [Category.assoc, hT, δ_σ₁]
  refine ⟨T, hT, ⟨h₂, ?_, ?_⟩, ⟨h₁, ?_, ?_⟩, hl⟩
  · rw [Category.assoc, hb, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
  · rw [comp_label isPullback_σ isPullback_id (stdSimplex.δ 2) (stdSimplex.δ 1)
      (stdSimplex.δ_comp_δ (i := 0) (j := 1) (by decide)).symm T hT, hl, k.δ_one_yonedaEquiv_symm]
  · rw [Category.assoc, hb, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁]
  · rw [comp_label isPullback_σ isPullback_id (stdSimplex.δ 1) (stdSimplex.δ 0)
      (stdSimplex.δ_comp_δ (i := 0) (j := 0) (by decide)).symm T hT, hl, k.δ_zero_yonedaEquiv_symm]

end CrossEdge

/-! ### Universal arrows -/

/-- Let `e` be a coCartesian edge and `f` an edge with the same source. Every triangle of the base
with first edge `p(e)` and long edge `p(f)` lifts to a triangle with these edges. -/
private theorem exists_triangle_of_isCocartesianEdge {X S : SSet.{u}} {p : X ⟶ S}
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsCocartesianEdge p e) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hf : stdSimplex.δ 1 ≫ e = stdSimplex.δ 1 ≫ f) (c : (Δ[2] : SSet.{u}) ⟶ S)
    (hc₂ : stdSimplex.δ 2 ≫ c = e ≫ p) (hc₁ : stdSimplex.δ 1 ≫ c = f ≫ p) :
    ∃ T : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ 2 ≫ T = e ∧ stdSimplex.δ 1 ≫ T = f ∧ T ≫ p = c := by
  let H := horn₂₀.isPushout.{u}
  let d := H.desc e f hf
  have hd₂ : horn₂₀.ι₀₁ ≫ d = e := H.inl_desc _ _ _
  have hd₁ : horn₂₀.ι₀₂ ≫ d = f := H.inr_desc _ _ _
  have sq : CommSq d (horn 2 0).ι p c := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₂, ← Category.assoc, horn.ι_ι, hc₂]
    · rw [← Category.assoc, hd₁, ← Category.assoc, horn.ι_ι, hc₁]⟩
  have h₀ : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁ := by
    rw [← cancel_mono (horn 2 (0 : Fin 3)).ι]
    refine (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι 0).trans ?_
    rw [horn₂₀.ι₀₁, horn.ι_ι]
    exact congrArg stdSimplex.map (by decide)
  obtain ⟨l⟩ := ((HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn p e).1 he 0 sq
    (by rw [h₀]; exact hd₂)).exists_lift
  have hl : (horn 2 (0 : Fin 3)).ι ≫ l.l = d := l.fac_left
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, hl]
    exact hd₂
  · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, hl]
    exact hd₁

private theorem isIso_of_isUniversal {𝒜 : Type*} {ℬ : Type*} [Category 𝒜] [Category ℬ] {R : 𝒜 ⥤ ℬ}
    {X : ℬ} {Y Y' : 𝒜} {v : X ⟶ R.obj Y} {v' : X ⟶ R.obj Y'}
    (h : Nonempty (StructuredArrow.mk v).IsUniversal)
    (h' : Nonempty (StructuredArrow.mk v').IsUniversal) (f : Y ⟶ Y') (hf : v ≫ R.map f = v') :
    IsIso f := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  let F : StructuredArrow.mk v ⟶ StructuredArrow.mk v' := StructuredArrow.homMk f hf
  have : IsIso F := ⟨h'.to _, IsInitial.hom_ext h _ _, IsInitial.hom_ext h' _ _⟩
  exact inferInstanceAs (IsIso ((StructuredArrow.proj X R).map F))

/-- The inclusion of the fiber over `1`. -/
private theorem exists_fiberInclusion (g : C ⟶ D) : ∃ (i : C ⟶ cylinder g)
    (hi : i ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 1)),
      label (isPullback_const C) i hi = 𝟙 _ := by
  obtain ⟨i, hi, -, h⟩ := exists_hom_label (isPullback_const C) (g := g) g (𝟙 _) rfl
  exact ⟨i, hi, h⟩

section Universal

variable {i : C ⟶ cylinder g} {hi : i ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 1)}
  (hl : label (isPullback_const C) i hi = 𝟙 _)

include hl in
private theorem label_comp_eq : i ≫ toBase g = g := by
  have h := label_comp (isPullback_const C) i hi
  rwa [hl, Category.id_comp, Category.id_comp, eq_comm] at h

include hl in
private theorem label_comp_fiber {Y : SSet.{u}} (k : Y ⟶ C)
    (h : (k ≫ i) ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    label (isPullback_const Y) (k ≫ i) h = k := by
  have e := comp_label (isPullback_const C) (isPullback_const _) k k
    ((Category.comp_id _).trans (Category.id_comp _).symm) i hi h
  rwa [hl, Category.comp_id] at e

include hl in
private theorem fiber_comp_eq {T : (Δ[2] : SSet.{u}) ⟶ cylinder g}
    (hT : T ≫ projection g = stdSimplex.σ 1) :
    stdSimplex.δ 0 ≫ T = label isPullback_σ T hT ≫ i := by
  have h₁ : (stdSimplex.δ 0 ≫ T) ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [Category.assoc, hT, isPullback_σ.w, SSet.comp_const]
  have h₂ : (label isPullback_σ T hT ≫ i) ≫ projection g =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [Category.assoc, hi, SSet.comp_const]
  have e₁ := comp_label isPullback_σ (isPullback_const _) (stdSimplex.δ 0) (𝟙 _)
    rfl T hT h₁
  have e₂ := label_comp_fiber hl (label isPullback_σ T hT) h₂
  rw [Category.id_comp] at e₁
  refine hom_ext_label (isPullback_const _) h₁ h₂ ?_ (e₁.trans e₂.symm)
  have := label_comp (isPullback_const _) _ h₁
  rw [Category.id_comp] at this
  rw [← this, e₁, Category.assoc, label_comp_eq hl]

include hl in
private theorem target_eq {e : (Δ[1] : SSet.{u}) ⟶ cylinder g} {d : D _⦋0⦌} {c : C _⦋0⦌}
    {u : Edge d (g.app _ c)} (h : IsCrossEdge e u) :
    stdSimplex.δ 0 ≫ e = SSet.yonedaEquiv.symm (i.app _ c) := by
  have h₁ : (stdSimplex.δ 0 ≫ e) ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [Category.assoc, h.over, Category.comp_id, SSet.stdSimplex.δ_zero_eq_const]
  rw [← SSet.yonedaEquiv_symm_comp]
  have h₂ : (SSet.yonedaEquiv.symm c ≫ i) ≫ projection g =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by rw [Category.assoc, hi, SSet.comp_const]
  refine hom_ext_label (isPullback_const _) h₁ h₂ ?_ ?_
  · rw [Category.assoc, Category.assoc, h.base, label_comp_eq hl, u.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_comp]
  · rw [label_comp_fiber hl, ← h.label_eq,
      comp_label isPullback_id (isPullback_const _) (stdSimplex.δ 0) (𝟙 _) rfl e h.over,
      Category.id_comp]

private theorem const_of_δ {f : (Δ[2] : SSet.{u}) ⟶ Δ[1]}
    (h₀ : stdSimplex.δ 0 ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (h₂ : stdSimplex.δ 2 ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    f = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun j ↦ ?_
  have h₀' := congrArg SSet.yonedaEquiv h₀
  have h₂' := congrArg SSet.yonedaEquiv h₂
  rw [stdSimplex.yonedaEquiv_δ_comp] at h₀' h₂'
  fin_cases j
  · exact congrArg (fun s : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ stdSimplex.asOrderHom s 0) h₂'
  · exact congrArg (fun s : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ stdSimplex.asOrderHom s 1) h₂'
  · exact congrArg (fun s : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ stdSimplex.asOrderHom s 1) h₀'

include hl in
/-- Triangles in the fiber are triangles of `C`. -/
private theorem nonempty_compStruct {x y z : C _⦋0⦌} {k : Edge x y} {l : Edge y z} {m : Edge x z}
    (s : Edge.CompStruct (k.map i) (l.map i) (m.map i)) : Nonempty (Edge.CompStruct k l m) := by
  let W : (Δ[2] : SSet.{u}) ⟶ cylinder g := SSet.yonedaEquiv.symm s.simplex
  have h₀ : stdSimplex.δ 0 ≫ W = SSet.yonedaEquiv.symm l.edge ≫ i := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀, SSet.yonedaEquiv_symm_comp]; rfl
  have h₁ : stdSimplex.δ 1 ≫ W = SSet.yonedaEquiv.symm m.edge ≫ i := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁, SSet.yonedaEquiv_symm_comp]; rfl
  have h₂ : stdSimplex.δ 2 ≫ W = SSet.yonedaEquiv.symm k.edge ≫ i := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂, SSet.yonedaEquiv_symm_comp]; rfl
  have hW : W ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 1) := const_of_δ
    (by rw [← Category.assoc, h₀, Category.assoc, hi, SSet.comp_const])
    (by rw [← Category.assoc, h₂, Category.assoc, hi, SSet.comp_const])
  have key (j : Fin 3) (r : (Δ[1] : SSet.{u}) ⟶ C) (hr : stdSimplex.δ j ≫ W = r ≫ i) :
      stdSimplex.δ j ≫ label (isPullback_const _) W hW = r := by
    have hj : (stdSimplex.δ j ≫ W) ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      rw [Category.assoc, hW, SSet.comp_const]
    have hj' : (r ≫ i) ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 1) := hr ▸ hj
    have e := comp_label (isPullback_const _) (isPullback_const _) (stdSimplex.δ j) (stdSimplex.δ j)
      ((Category.comp_id _).trans (Category.id_comp _).symm) W hW hj
    rw [← e, ← label_comp_fiber hl r hj']
    congr 1
  refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (label (isPullback_const _) W hW)) ?_ ?_ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, key _ _ h₂, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, key _ _ h₀, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, key _ _ h₁, Equiv.apply_symm_apply]

/-- An edge `u : d ⟶ g(c)` is universal if its class in the homotopy category is a universal arrow
from `d` to `g`. In general this is weaker than `HigherToposTheory.IsUniversalArrow`, which asks for
equivalences of mapping spaces and not only for bijections between the sets of homotopy classes
(`HigherToposTheory.bijective_homMk_comp_map_of_universalArrow`). -/
def IsUniversalEdge {d : D _⦋0⦌} {c : C _⦋0⦌} (u : Edge d (g.app _ c)) : Prop :=
  Nonempty (StructuredArrow.mk (T := mapHomotopyCategory g) (Y := HomotopyCategory.mk c)
    (homMk u)).IsUniversal

private theorem isUniversalEdge_iff_of_eq {d : D _⦋0⦌} {c : C _⦋0⦌} {u : Edge d (g.app _ c)}
    {v : HomotopyCategory.mk d ⟶ (mapHomotopyCategory g).obj (HomotopyCategory.mk c)}
    (h : v = homMk u) : Nonempty (StructuredArrow.mk v).IsUniversal ↔ IsUniversalEdge u := by
  subst h
  exact Iff.rfl

private theorem isUniversalEdge_iff {d : D _⦋0⦌} {c : C _⦋0⦌} (u : Edge d (g.app _ c)) :
    IsUniversalEdge u ↔ ∀ x : C _⦋0⦌, Function.Bijective
      fun f : HomotopyCategory.mk c ⟶ HomotopyCategory.mk x ↦
        homMk u ≫ (mapHomotopyCategory g).map f := by
  refine (nonempty_isUniversal_mk_iff_bijective _).trans ⟨fun h x ↦ h _, fun h Z ↦ ?_⟩
  induction Z using SSet.HomotopyCategory.rec with
  | mk x => exact h x

/-- The triangle of the cylinder over the interval, as a composition of edges. -/
private theorem nonempty_compStruct_cylinder {T : (Δ[2] : SSet.{u}) ⟶ cylinder g}
    {x y z : (cylinder g) _⦋0⦌}
    {E : Edge x y} {K : Edge y z} {H : Edge x z}
    (h₂ : stdSimplex.δ 2 ≫ T = SSet.yonedaEquiv.symm E.edge)
    (h₀ : stdSimplex.δ 0 ≫ T = SSet.yonedaEquiv.symm K.edge)
    (h₁ : stdSimplex.δ 1 ≫ T = SSet.yonedaEquiv.symm H.edge) :
    ∃ τ : Edge.CompStruct E K H, τ.simplex = SSet.yonedaEquiv T :=
  ⟨Edge.CompStruct.mk (SSet.yonedaEquiv T)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]), rfl⟩

variable [C.Quasicategory] [D.Quasicategory]

/-- An edge of the cylinder that is coCartesian belongs to a universal arrow. -/
theorem IsCrossEdge.isUniversalEdge {e : (Δ[1] : SSet.{u}) ⟶ cylinder g} {d : D _⦋0⦌} {c : C _⦋0⦌}
    {u : Edge d (g.app _ c)} (h : IsCrossEdge e u) (he : IsCocartesianEdge (projection g) e) :
    IsUniversalEdge u := by
  obtain ⟨i, hi, hl⟩ := exists_fiberInclusion g
  refine (isUniversalEdge_iff u).2 fun x ↦ ⟨fun φ φ' hφ ↦ ?_, fun ψ ↦ ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k : Edge c x, homMk k = φ := exists_edge_of_homotopyCategory_hom φ
    obtain ⟨k', rfl⟩ : ∃ k : Edge c x, homMk k = φ' := exists_edge_of_homotopyCategory_hom φ'
    obtain ⟨v, hv⟩ : ∃ v : Edge d (g.app _ x), homMk v =
        homMk u ≫ (mapHomotopyCategory g).map (homMk k) :=
      exists_edge_of_homotopyCategory_hom (x := .mk d) (y := .mk (g.app _ x)) _
    obtain ⟨s⟩ :=
      LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hv.symm
    obtain ⟨s'⟩ :=
      LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      (hφ.symm.trans hv.symm)
    obtain ⟨T, hT, h₂, h₁, hk⟩ := exists_triangle_of_edge s
    obtain ⟨T', hT', h₂', h₁', hk'⟩ := exists_triangle_of_edge s'
    let E : Edge (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e)) (i.app _ c) := Edge.mk (SSet.yonedaEquiv e)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, target_eq hl h, Equiv.apply_symm_apply])
    let e₁ := stdSimplex.δ 1 ≫ T
    let H : Edge (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e)) (i.app _ x) :=
      Edge.mk (SSet.yonedaEquiv e₁)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₁.source_eq h])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, target_eq hl h₁, Equiv.apply_symm_apply])
    have hE : SSet.yonedaEquiv.symm E.edge = e := Equiv.symm_apply_apply _ _
    have hH : SSet.yonedaEquiv.symm H.edge = e₁ := Equiv.symm_apply_apply _ _
    obtain ⟨τ, hτ⟩ := nonempty_compStruct_cylinder (E := E) (K := k.map i) (H := H)
      (h₂.eq h |>.trans hE.symm)
      (by rw [fiber_comp_eq hl hT, hk, SSet.yonedaEquiv_symm_comp]; rfl) hH.symm
    obtain ⟨τ', hτ'⟩ := nonempty_compStruct_cylinder (E := E) (K := k'.map i) (H := H)
      (h₂'.eq h |>.trans hE.symm)
      (by rw [fiber_comp_eq hl hT', hk', SSet.yonedaEquiv_symm_comp]; rfl)
      ((h₁'.eq h₁).trans hH.symm)
    obtain ⟨w⟩ := HigherAlgebra.Quasicategory.nonempty_compStruct_id_of_isCocartesianEdge
      (p := projection g) (by rwa [hE]) τ τ' (by
        rw [hτ, hτ', ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hT, hT'])
    obtain ⟨w'⟩ := nonempty_compStruct hl (l := Edge.id x) (w.ofEq rfl
      (Edge.ext_iff.1 (Edge.map_id x i)).symm rfl)
    have := HomotopyCategory.homMk_comp_homMk w'
    rwa [HomotopyCategory.homMk_id, Category.comp_id] at this
  · obtain ⟨v, rfl⟩ : ∃ v : Edge d (g.app _ x), homMk v = ψ :=
      exists_edge_of_homotopyCategory_hom ψ
    obtain ⟨e', h'⟩ := exists_isCrossEdge v
    obtain ⟨T, h₂, h₁, hT⟩ := exists_triangle_of_isCocartesianEdge he e' (h.source_eq h')
      (stdSimplex.σ 1) (δ_σ₂.trans h.over.symm) (δ_σ₁.trans h'.over.symm)
    subst h₂ h₁
    obtain ⟨k, ⟨s⟩, -⟩ := exists_edge_of_triangle hT h h'
    exact ⟨homMk k, HomotopyCategory.homMk_comp_homMk s⟩

/-- If the cylinder is a coCartesian fibration, then its edges that belong to universal arrows are
coCartesian. -/
theorem IsCrossEdge.isCocartesianEdge (hp : IsCocartesianFibration (projection g))
    {e : (Δ[1] : SSet.{u}) ⟶ cylinder g} {d : D _⦋0⦌} {c : C _⦋0⦌} {u : Edge d (g.app _ c)}
    (h : IsCrossEdge e u) (hu : IsUniversalEdge u) : IsCocartesianEdge (projection g) e := by
  obtain ⟨i, hi, hl⟩ := exists_fiberInclusion g
  have hp' := (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp
  have := hp'.1
  have : (cylinder g).Quasicategory :=
    HigherToposTheory.quasicategory_of_innerFibration_stdSimplex (projection g)
  obtain ⟨e', h₁, he', hc⟩ := hp'.2 (𝟙 _) (stdSimplex.δ 1 ≫ e)
    (by rw [Category.assoc, h.over])
  obtain ⟨d', c', u', h'⟩ := exists_isCrossEdge_of_over e' he'
  obtain rfl : d' = d := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← u.δ_one_yonedaEquiv_symm, ← u'.δ_one_yonedaEquiv_symm, ← h.base, ← h'.base,
      ← Category.assoc, h₁, Category.assoc]
  have hu' := h'.isUniversalEdge hc
  obtain ⟨T, h₂, h₃, hT⟩ := exists_triangle_of_isCocartesianEdge hc e h₁
    (stdSimplex.σ 1) (δ_σ₂.trans h'.over.symm) (δ_σ₁.trans h.over.symm)
  subst h₂ h₃
  obtain ⟨k, ⟨s⟩, hk⟩ := exists_edge_of_triangle hT h' h
  have hki : IsIso (homMk k) :=
    isIso_of_isUniversal hu' hu (homMk k) (HomotopyCategory.homMk_comp_homMk s)
  have : IsIso (homMk (k.map i)) := inferInstanceAs (IsIso ((mapHomotopyCategory i).map (homMk k)))
  let E : Edge (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ T)) (i.app _ c') :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ T))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, target_eq hl h', Equiv.apply_symm_apply])
  let H : Edge (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ T)) (i.app _ c) :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ T))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h'.source_eq h])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, target_eq hl h, Equiv.apply_symm_apply])
  have hE : SSet.yonedaEquiv.symm E.edge = stdSimplex.δ 2 ≫ T := Equiv.symm_apply_apply _ _
  have hH : SSet.yonedaEquiv.symm H.edge = stdSimplex.δ 1 ≫ T := Equiv.symm_apply_apply _ _
  obtain ⟨τ, -⟩ := nonempty_compStruct_cylinder (E := E) (K := k.map i) (H := H) hE.symm
    (by rw [fiber_comp_eq hl hT, hk, SSet.yonedaEquiv_symm_comp]; rfl) hH.symm
  rw [← hH]
  exact (HigherAlgebra.Quasicategory.isCocartesianEdge_iff_of_compStruct τ (by rwa [hE])).1
    (HigherAlgebra.Quasicategory.isCocartesianEdge_of_isIso_homMk _ _)

/-- The cylinder of `g` is a coCartesian fibration if and only if `g` has a left adjoint. -/
theorem isCocartesianFibration_projection_iff :
    IsCocartesianFibration (projection g) ↔ ∃ f : D ⟶ C, IsQuasicategoryLeftAdjoint f g :=
  (HigherToposTheory.CartesianIntervalCorrespondence.correspondence
    g).isCocartesianFibration_iff_exists_leftAdjoint
      (HigherToposTheory.CartesianIntervalCorrespondence.isCartesianFibration_correspondence g)
      (HigherToposTheory.CartesianIntervalCorrespondence.isAssociatedRight g)

end Universal

/-! ### Squares -/

section Squares

variable {C' D' : SSet.{u}} {g' : C' ⟶ D'} {a : C ⟶ C'} {b : D ⟶ D'}
  {m : cylinder g ⟶ cylinder g'} {hm : m ≫ projection g' = projection g}

/-- A map of cylinders that is given by a strictly commutative square sends the edge of `u` to the
edge of the image of `u`. -/
theorem IsCrossEdge.comp (h₀ : m ≫ toBase g' = toBase g ≫ b)
    (h₁ : fiberMap m hm ≫ toLabel g' = toLabel g ≫ a) {e : (Δ[1] : SSet.{u}) ⟶ cylinder g}
    {d : D _⦋0⦌} {c : C _⦋0⦌} {u : Edge d (g.app _ c)} (h : IsCrossEdge e u)
    {u' : Edge (b.app _ d) (g'.app _ (a.app _ c))} (hu : u'.edge = b.app _ u.edge) :
    IsCrossEdge (e ≫ m) u' := by
  have he : (e ≫ m) ≫ projection g' = 𝟙 _ := by rw [Category.assoc, hm, h.over]
  refine ⟨he, ?_, ?_⟩
  · rw [Category.assoc, h₀, ← Category.assoc, h.base, SSet.yonedaEquiv_symm_comp, hu]
  · have e₁ : fiberMap (e ≫ m) he = fiberMap e h.over ≫ fiberMap m hm := by
      apply pullback.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [label, e₁, Category.assoc, h₁, ← SSet.yonedaEquiv_symm_comp, ← h.label_eq, label]
    simp only [Category.assoc]

variable [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory] [D'.Quasicategory]

/-- A square of ∞-categories that commutes strictly is left adjointable if and only if the cylinders
of its horizontal functors are coCartesian fibrations and the map of cylinders preserves coCartesian
edges over the interval. -/
theorem leftAdjointable_iff_of_comp_eq (h₀ : m ≫ toBase g' = toBase g ≫ b)
    (h₁ : fiberMap m hm ≫ toLabel g' = toLabel g ≫ a) (w : g ≫ b = a ≫ g') :
    LeftAdjointable (eqToIso (congrArg HigherToposTheory.functorHomotopyObj w)) ↔
      IsCocartesianFibration (projection g) ∧ IsCocartesianFibration (projection g') ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ cylinder g, e ≫ projection g = 𝟙 _ →
          IsCocartesianEdge (projection g) e → IsCocartesianEdge (projection g') (e ≫ m) := by
  rw [leftAdjointable_iff_isUniversal, isCocartesianFibration_projection_iff,
    isCocartesianFibration_projection_iff]
  refine and_congr_right fun hg ↦ and_congr_right fun hg' ↦ ?_
  have ht {d : D _⦋0⦌} {c : C _⦋0⦌} (u : Edge d (g.app _ c)) :
      ∃ u' : Edge (b.app _ d) (g'.app _ (a.app _ c)), u'.edge = b.app _ u.edge ∧
        (Nonempty (StructuredArrow.mk (T := mapHomotopyCategory g')
          (Y := HomotopyCategory.mk (a.app _ c)) ((mapHomotopyCategory b).map (homMk u) ≫
            natTransComponent (eqToIso (congrArg HigherToposTheory.functorHomotopyObj w)).hom
              c)).IsUniversal ↔ IsUniversalEdge u') := by
    obtain ⟨u', hu', hu''⟩ := exists_edge_eqToHom w c (u.map b)
    exact ⟨u', hu', isUniversalEdge_iff_of_eq hu''⟩
  constructor
  · intro h e he hc
    obtain ⟨d, c, u, hu⟩ := exists_isCrossEdge_of_over e he
    obtain ⟨u', hu', hu''⟩ := ht u
    have := hu''.1 (h d c (homMk u) (hu.isUniversalEdge hc))
    exact (hu.comp h₀ h₁ hu').isCocartesianEdge (isCocartesianFibration_projection_iff.2 hg') this
  · intro h d c φ hφ
    obtain ⟨u, rfl⟩ : ∃ u : Edge d (g.app _ c), homMk u = φ :=
      exists_edge_of_homotopyCategory_hom φ
    obtain ⟨u', hu', hu''⟩ := ht u
    obtain ⟨e, he⟩ := exists_isCrossEdge u
    exact hu''.2 ((he.comp h₀ h₁ hu').isUniversalEdge
      (h e he.over (he.isCocartesianEdge (isCocartesianFibration_projection_iff.2 hg) hφ)))

end Squares

end

end HigherAlgebra.AdjointableDiagrams.CartesianCylinder
