module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.RelativeColimitInvariance
-- The projection of the localization correspondence has no public description as the restriction of
-- the projection of the cylinder, so its definition is unfolded.
import all HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.ReflectorUnitEdges
import HigherToposTheory.Chapter6.CechNerveFunctor
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import HigherToposTheory.Chapter6.LocalizationIntersection
import HigherToposTheory.Chapter7.ProductWedgeComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration

/-!
# Localizations of coCartesian fibrations

Let `p : C ⟶ D` be a coCartesian fibration of quasicategories, and let `P` and `Q` be properties of
the objects of `C` and `D` such that `p` restricts to a functor `q` between the full subcategories
on `P` and `Q`. Suppose that the full subcategory on `P` is reflective, with reflector `K`, and that
`p` sends the edges inverted by the objects of `P` to edges inverted by the objects of `Q`. Then `K`
sends `p`-coCartesian edges to `q`-coCartesian edges, and if `P` is closed under equivalences, then
`q` is a coCartesian fibration. In particular this applies to the essential images of two
localization functors.

For the first statement, let `M` be the full subcategory of `C × Δ¹` on all objects over `0` and the
objects over `1` with the property `P`, and let `N` be the one of `D × Δ¹` for `Q`. The unit of the
reflection defines a map `C × Δ¹ ⟶ M`. The images of the edges `{x} × Δ¹` are coCartesian over `Δ¹`,
and so are their images in `N`, hence they are coCartesian for `M ⟶ N`. A `p`-coCartesian edge of
`C` is coCartesian for `M ⟶ N` at the end over `0`. Two out of three for coCartesian edges, applied
to the two triangles of the square of the unit, gives the end over `1`, where the fiber of `M ⟶ N`
is `q`.

For the second statement, an edge of the full subcategory on `Q` is lifted to `C`, and the lift is
moved into the full subcategory on `P` by `K`. The result lies over the composite of the given edge
with an equivalence. Since `q` is an isofibration, the lift can be corrected.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory
open LeanFormalizations.Quasicategories (opEdgeMap_comp
  ArrowHomotopyComparison.compStruct_of_homMk_comp_eq innerFibrations_iff_op_innerFibrations
  isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
  quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges)
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {C D X Y : SSet.{u}}

/-! ### Triangles -/

/-- The two triangles of the square that a cylinder `H` on `X` attaches to an edge `g` of `X`. -/
private theorem exists_cylinder_triangles (H : X ⊗ Δ[1] ⟶ Y) (g : (Δ[1] : SSet.{u}) ⟶ X) :
    ∃ σ σ' : (Δ[2] : SSet.{u}) ⟶ Y, stdSimplex.δ 1 ≫ σ = stdSimplex.δ 1 ≫ σ' ∧
      stdSimplex.δ 2 ≫ σ = lift (SSet.const (edgeSource g)) (𝟙 _) ≫ H ∧
      stdSimplex.δ 0 ≫ σ = g ≫ ι₁ ≫ H ∧ stdSimplex.δ 2 ≫ σ' = g ≫ ι₀ ≫ H ∧
      stdSimplex.δ 0 ≫ σ' = lift (SSet.const (edgeTarget g)) (𝟙 _) ≫ H := by
  have h₂₀ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
    refine (stdSimplex.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)).trans ?_
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have h₀₁ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
    refine (stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)).trans ?_
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have h₀₀ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.δ_comp_σ_self (i := (0 : Fin 2))
  have h₁₀ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2))
  have h₁₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
  have h₂₁ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
  refine ⟨lift (stdSimplex.σ 0 ≫ g) (stdSimplex.σ 1) ≫ H,
    lift (stdSimplex.σ 1 ≫ g) (stdSimplex.σ 0) ≫ H, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [CartesianMonoidalCategory.comp_lift_assoc, reassoc_of% h₂₀, reassoc_of% h₀₁,
      reassoc_of% h₀₀, reassoc_of% h₁₀, reassoc_of% h₁₁, reassoc_of% h₂₁, h₂₀, h₀₁, h₀₀, h₁₀, h₁₁,
      h₂₁, SSet.const_comp]
  · rw [← Category.assoc g]
    congr 1
  · rw [← Category.assoc g]
    congr 1

/-- The first two faces of a triangle have the same source. -/
private theorem δ_one_comp_δ_one (s : (Δ[2] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ s =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ s :=
  (stdSimplex.δ_comp_δ_assoc (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide) s).symm

/-- Two composable edges over two edges of a triangle in the base of an inner fibration are two
edges of a triangle over it. -/
private theorem exists_triangle_of_innerFibration (q : X ⟶ Y) [InnerFibration q]
    {f g : (Δ[1] : SSet.{u}) ⟶ X} (h : stdSimplex.δ 0 ≫ f = stdSimplex.δ 1 ≫ g)
    (s : (Δ[2] : SSet.{u}) ⟶ Y) (h₂ : stdSimplex.δ 2 ≫ s = f ≫ q)
    (h₀ : stdSimplex.δ 0 ≫ s = g ≫ q) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 2 ≫ τ = f ∧ stdSimplex.δ 0 ≫ τ = g ∧ τ ≫ q = s := by
  obtain ⟨a, ha₂, ha₀⟩ := horn₂₁.isPushout.exists_desc f g h
  have sq : CommSq a (horn 2 1).ι q s := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, ha₂, ← Category.assoc, horn.ι_ι, h₂]
    · rw [← Category.assoc, ha₀, ← Category.assoc, horn.ι_ι, h₀]⟩
  obtain ⟨l⟩ := ((mem_innerFibrations q _
    (innerHornInclusions.intro (1 : Fin 3) (by decide) (by decide))).sq_hasLift sq).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι_assoc (1 : Fin 3) (2 : Fin 3) (by decide), l.fac_left, ha₂]
  · rw [← horn.ι_ι_assoc (1 : Fin 3) (0 : Fin 3) (by decide), l.fac_left, ha₀]

/-- If the last edge of a triangle is invertible, then its first edge is the composite of the long
edge with an inverse of the last edge. -/
private theorem exists_inverse_triangle [Y.Quasicategory] (s : (Δ[2] : SSet.{u}) ⟶ Y)
    (h : IsEquivalenceEdge (stdSimplex.δ 0 ≫ s)) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ Y, stdSimplex.δ 2 ≫ t = stdSimplex.δ 1 ≫ s ∧
      stdSimplex.δ 1 ≫ t = stdSimplex.δ 2 ≫ s ∧ IsEquivalenceEdge (stdSimplex.δ 0 ≫ t) := by
  obtain ⟨r, rfl⟩ := SSet.yonedaEquiv.symm.surjective s
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, τ, rfl⟩ := Edge.CompStruct.exists_of_simplex r
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀] at h
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct e₁₂).1
    (isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _) h)
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show HomotopyCategory.homMk e₀₂ ≫ HomotopyCategory.homMk I.inv = HomotopyCategory.homMk e₀₁ by
      rw [← HomotopyCategory.homMk_comp_homMk τ, Category.assoc,
        HomotopyCategory.homMk_comp_homMk I.homInvId, HomotopyCategory.homMk_id, Category.comp_id])
  refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, τ.d₁]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, τ.d₂]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
    exact isIso_homMk_of_edge_eq I.inv _ (Equiv.apply_symm_apply _ _).symm
      ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨⟨_, I.invHomId, I.homInvId⟩⟩)

/-- In a triangle with coCartesian first edge, the last edge is coCartesian exactly when the long
edge is. -/
private theorem isCocartesianEdge_last_iff_long [Y.Quasicategory] (q : X ⟶ Y) [InnerFibration q]
    (σ : (Δ[2] : SSet.{u}) ⟶ X) (h : IsCocartesianEdge q (stdSimplex.δ 2 ≫ σ)) :
    IsCocartesianEdge q (stdSimplex.δ 0 ≫ σ) ↔ IsCocartesianEdge q (stdSimplex.δ 1 ≫ σ) := by
  simp only [isCocartesianEdge_iff_shared] at h ⊢
  exact isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first q σ h

/-- An equivalence is coCartesian for every inner fibration. -/
private theorem isCocartesianEdge_of_isEquivalenceEdge [X.Quasicategory] [Y.Quasicategory]
    (q : X ⟶ Y) [InnerFibration q] {e : (Δ[1] : SSet.{u}) ⟶ X} (h : IsEquivalenceEdge e) :
    IsCocartesianEdge q e :=
  (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct q e
      ((isIso_homMk_iff_nonempty_invStruct _).1 h))

/-- Let `q` be an isofibration of quasicategories and `s` a triangle of the base with invertible
last edge. If the long edge of `s` has a coCartesian lift with source `x`, then so does the first
edge of `s`. -/
theorem exists_isCocartesianEdge_of_isEquivalenceEdge [X.Quasicategory] [Y.Quasicategory]
    {q : X ⟶ Y} (hq : quasicategoryIsofibrations q) (s : (Δ[2] : SSet.{u}) ⟶ Y)
    (hs : IsEquivalenceEdge (stdSimplex.δ 0 ≫ s)) {d : (Δ[1] : SSet.{u}) ⟶ X}
    (hd : IsCocartesianEdge q d) (hds : d ≫ q = stdSimplex.δ 1 ≫ s) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ (1 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ d ∧
      e ≫ q = stdSimplex.δ 2 ≫ s ∧ IsCocartesianEdge q e := by
  obtain ⟨_, hlift⟩ :=
    (quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges q).1 hq
  obtain ⟨t, t₂, t₁, t₀⟩ := exists_inverse_triangle s hs
  obtain ⟨k, k₁, k₂, k₃⟩ := hlift (stdSimplex.δ (0 : Fin 2) ≫ d) (stdSimplex.δ 0 ≫ t)
    (by
      rw [Category.assoc, hds, ← t₂]
      exact (stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) t))
    ((isIso_homMk_iff_nonempty_invStruct _).1 t₀)
  obtain ⟨τ, τ₂, τ₀, hτ⟩ :=
    exists_triangle_of_innerFibration q k₁.symm t (t₂.trans hds.symm) k₂.symm
  refine ⟨stdSimplex.δ 1 ≫ τ, ?_, by rw [Category.assoc, hτ, t₁],
    (isCocartesianEdge_last_iff_long q τ (by rwa [τ₂])).1 ?_⟩
  · rw [δ_one_comp_δ_one, τ₂]
  · rw [τ₀]
    exact isCocartesianEdge_of_isEquivalenceEdge q ((isIso_homMk_iff_nonempty_invStruct _).2 k₃)

/-- An edge is coCartesian for `q` if it is coCartesian for `q ≫ r` and its image is coCartesian for
`r`. -/
private theorem isCocartesianEdge_of_comp {Z : SSet.{u}} (q : X ⟶ Y) [InnerFibration q] (r : Y ⟶ Z)
    {e : (Δ[1] : SSet.{u}) ⟶ X} (h : IsCocartesianEdge (q ≫ r) e)
    (h' : IsCocartesianEdge r (e ≫ q)) : IsCocartesianEdge q e := by
  have : InnerFibration (opFunctor.map q) := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations q).1
      (mem_innerFibrations q))
  refine isCartesianEdge_of_isCartesianEdge_comp (opFunctor.map q) (opFunctor.map r) _ ?_ ?_
  · rwa [← opEdgeMap_comp]
  · rwa [← Functor.map_comp]

/-! ### Full subcategories -/

/-- Every edge of a full subcategory is coCartesian for the inclusion. -/
private theorem isCocartesianEdge_fullSubcategory_ι (P : ObjectProperty X.HomotopyCategory)
    (e : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u})) :
    IsCocartesianEdge (fullSubcategory X P).ι e := by
  refine (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2 fun n d c sq _ ↦ ?_
  have hc : Subcomplex.range c ≤ fullSubcategory X P := by
    refine range_le_fullSubcategory_of_vertices P c fun v ↦ ?_
    let v' : (Λ[0 + n + 2, 0] : SSet.{u}) _⦋0⦌ := ⟨v, by rw [horn_obj_zero]; trivial⟩
    have hv : (d.app (op ⦋0⦌) v').val = c.app (op ⦋0⦌) v :=
      (ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v' :)
    exact hv ▸ (mem_fullSubcategory_obj_zero P _).1 (d.app (op ⦋0⦌) v').property
  exact CommSq.HasLift.mk' ⟨Subcomplex.lift c hc,
    by rw [← cancel_mono (fullSubcategory X P).ι, Category.assoc, Subcomplex.lift_ι, sq.w],
    Subcomplex.lift_ι _ _⟩

/-- A triangle lies in a full subcategory if its first edge and one other edge do. -/
private theorem exists_lift_triangle {P : ObjectProperty X.HomotopyCategory}
    (s : (Δ[2] : SSet.{u}) ⟶ X) (a b : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u}))
    (h₂ : stdSimplex.δ 2 ≫ s = a ≫ (fullSubcategory X P).ι) {i : Fin 3} (hi : i ≠ 2)
    (h : stdSimplex.δ i ≫ s = b ≫ (fullSubcategory X P).ι) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u}),
      t ≫ (fullSubcategory X P).ι = s := by
  have key {j : Fin 3} {c : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u})}
      (hc : stdSimplex.δ j ≫ s = c ≫ (fullSubcategory X P).ι) (w : (Δ[1] : SSet.{u}) _⦋0⦌) :
      P (HomotopyCategory.mk (s.app (op ⦋0⦌) ((stdSimplex.δ j).app (op ⦋0⦌) w))) := by
    have hw : s.app (op ⦋0⦌) ((stdSimplex.δ j).app (op ⦋0⦌) w) = (c.app (op ⦋0⦌) w).val :=
      ConcreteCategory.congr_hom (congr_app hc (op ⦋0⦌)) w
    exact hw ▸ (mem_fullSubcategory_obj_zero P _).1 (c.app (op ⦋0⦌) w).property
  refine ⟨Subcomplex.lift s (range_le_fullSubcategory_of_vertices P s fun v ↦ ?_),
    Subcomplex.lift_ι _ _⟩
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k
  · convert key h₂ (stdSimplex.obj₀Equiv.symm 0)
    apply stdSimplex.obj₀Equiv.injective; rfl
  · convert key h₂ (stdSimplex.obj₀Equiv.symm 1)
    apply stdSimplex.obj₀Equiv.injective; rfl
  · convert key h (stdSimplex.obj₀Equiv.symm 1)
    apply stdSimplex.obj₀Equiv.injective
    fin_cases i
    · rfl
    · rfl
    · exact absurd rfl hi

/-- An edge between objects with the property `P` is invertible if the objects with the property `P`
see it as invertible. -/
private theorem isEquivalenceEdge_of_mem_arrowsInvertedBy [X.Quasicategory]
    {P : ObjectProperty X.HomotopyCategory} {f : (Δ[1] : SSet.{u}) ⟶ X}
    (hf : f ∈ arrowsInvertedBy P) (h₀ : P (HomotopyCategory.mk (edgeSource f)))
    (h₁ : P (HomotopyCategory.mk (edgeTarget f))) : IsEquivalenceEdge f := by
  obtain ⟨r, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  obtain ⟨x, y, e, rfl⟩ := Edge.exists_of_simplex r
  have h := (isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).2 ⟨h₁, hf⟩
  have hx : edgeSource (SSet.yonedaEquiv.symm e.edge) = x := by
    change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) = x
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, ← SimplexCategory.δ_one_eq_const]
    exact e.src_eq
  rw [hx] at h₀
  exact isIso_homMk_of_edge_eq e _ (Equiv.apply_symm_apply _ _).symm (h.isIso_homMk_of_mem h₀)

/-- If `p` restricts to a functor between the full subcategories on `P` and `Q`, then `p` sends
objects with the property `P` to objects with the property `Q`. -/
private theorem prop_map {p : C ⟶ D} {P : ObjectProperty C.HomotopyCategory}
    {Q : ObjectProperty D.HomotopyCategory}
    {q : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory D Q : SSet.{u})}
    (hq : q ≫ (fullSubcategory D Q).ι = (fullSubcategory C P).ι ≫ p) {x : C _⦋0⦌}
    (hx : P (HomotopyCategory.mk x)) : Q (HomotopyCategory.mk (p.app (op ⦋0⦌) x)) := by
  let y : (fullSubcategory C P : SSet.{u}) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩
  have hy : (q.app (op ⦋0⦌) y).val = p.app (op ⦋0⦌) x :=
    (ConcreteCategory.congr_hom (congr_app hq (op ⦋0⦌)) y :)
  exact hy ▸ (mem_fullSubcategory_obj_zero Q _).1 (q.app (op ⦋0⦌) y).property

/-- The vertices of the edge that a cylinder attaches to a vertex `x`. -/
private theorem cylinder_edge_app (H : X ⊗ Δ[1] ⟶ Y) (x : X _⦋0⦌) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (lift (SSet.const x) (𝟙 _) ≫ H).app (op ⦋0⦌) v =
      (lift (𝟙 X) (SSet.const v) ≫ H).app (op ⦋0⦌) x := by
  have hc {A B : SSet.{u}} (b : B _⦋0⦌) (a : A _⦋0⦌) :
      (SSet.const b : A ⟶ B).app (op ⦋0⦌) a = b := by
    change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from SimplexCategory.hom_zero_zero _]
    exact ConcreteCategory.congr_hom (B.map_id _) b
  exact congrArg (H.app (op ⦋0⦌)) (Prod.ext (hc x v) (hc v x).symm)

/-- The product with a fixed simplicial set is a base change. -/
private theorem isPullback_fst_whiskerRight (p : X ⟶ Y) (T : SSet.{u}) :
    IsPullback (fst X T) (p ▷ T) p (fst Y T) := by
  refine IsPullback.mk' (by simp) (fun _ a b h h' ↦ ?_) fun U a b h ↦
    ⟨lift a (b ≫ snd Y T), by simp, ?_⟩
  · exact CartesianMonoidalCategory.hom_ext _ _ h (by simpa using h' =≫ snd Y T)
  · apply CartesianMonoidalCategory.hom_ext <;> simp [h]

/-! ### Cylinders of localizations -/

/-- If `H` starts at the identity, then the edge of `H` at `x` starts at `x`. -/
private theorem edgeSource_cylinder {H : X ⊗ Δ[1] ⟶ X} (h : ι₀ ≫ H = 𝟙 X) (x : X _⦋0⦌) :
    edgeSource (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H) = x := by
  rw [edgeSource, cylinder_edge_app]
  change (ι₀ ≫ H).app (op ⦋0⦌) x = x
  rw [h]
  rfl

/-- If `H` ends in the full subcategory on `P`, then so do its edges. -/
private theorem prop_edgeTarget_cylinder {P : ObjectProperty X.HomotopyCategory}
    {K : X ⟶ (fullSubcategory X P : SSet.{u})} {H : X ⊗ Δ[1] ⟶ X}
    (h : ι₁ ≫ H = K ≫ (fullSubcategory X P).ι) (x : X _⦋0⦌) :
    P (HomotopyCategory.mk (edgeTarget (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H))) := by
  rw [edgeTarget, cylinder_edge_app]
  change P (HomotopyCategory.mk ((ι₁ ≫ H).app (op ⦋0⦌) x))
  rw [h]
  exact (mem_fullSubcategory_obj_zero P _).1 (K.app (op ⦋0⦌) x).property

/-- The full subcategory of the cylinder on `X` on all objects over `0` and on the objects over `1`
with the property `P`. -/
private abbrev cyl (X : SSet.{u}) (P : ObjectProperty X.HomotopyCategory) :=
  fullSubcategory (X ⊗ (Δ[1] : SSet.{u})) (localizationSubcomplexProp X P)

section

variable {p : C ⟶ D} {P : ObjectProperty C.HomotopyCategory} {Q : ObjectProperty D.HomotopyCategory}
  {q : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory D Q : SSet.{u})}

/-- The inclusion of the end over `1`. -/
private theorem exists_end (X : SSet.{u}) (P : ObjectProperty X.HomotopyCategory) :
    ∃ j : (fullSubcategory X P : SSet.{u}) ⟶ (cyl X P : SSet.{u}),
      j ≫ (cyl X P).ι = (fullSubcategory X P).ι ≫ ι₁ :=
  ⟨Subcomplex.lift ((fullSubcategory X P).ι ≫ ι₁)
    (range_le_fullSubcategory_of_vertices _ _ fun x _ ↦
      (mem_fullSubcategory_obj_zero P _).1 x.property), Subcomplex.lift_ι _ _⟩

/-- The restriction of `p` to the full subcategories is the fiber over `1` of the map of
cylinders. -/
private theorem isPullback_end (hq : q ≫ (fullSubcategory D Q).ι = (fullSubcategory C P).ι ≫ p)
    {m : (cyl C P : SSet.{u}) ⟶ (cyl D Q : SSet.{u})}
    (hm : m ≫ (cyl D Q).ι = (cyl C P).ι ≫ p ▷ (Δ[1] : SSet.{u}))
    {j : (fullSubcategory C P : SSet.{u}) ⟶ (cyl C P : SSet.{u})}
    (hj : j ≫ (cyl C P).ι = (fullSubcategory C P).ι ≫ ι₁)
    {j' : (fullSubcategory D Q : SSet.{u}) ⟶ (cyl D Q : SSet.{u})}
    (hj' : j' ≫ (cyl D Q).ι = (fullSubcategory D Q).ι ≫ ι₁) : IsPullback j q m j' := by
  have hw : j ≫ m = q ≫ j' := by
    rw [← cancel_mono (cyl D Q).ι, Category.assoc, Category.assoc, hm, hj', reassoc_of% hj,
      reassoc_of% hq]
    congr 1
  have : Mono j := by
    have : Mono (j ≫ (cyl C P).ι ≫ fst C (Δ[1] : SSet.{u})) := by
      rw [reassoc_of% hj, ι₁_fst, Category.comp_id]
      infer_instance
    exact mono_of_mono j ((cyl C P).ι ≫ fst C (Δ[1] : SSet.{u}))
  refine IsPullback.mk' hw (fun _ _ _ h _ ↦ (cancel_mono j).1 h) fun T a b h ↦ ?_
  have h' : a ≫ (cyl C P).ι ≫ p ▷ (Δ[1] : SSet.{u}) = b ≫ (fullSubcategory D Q).ι ≫ ι₁ := by
    rw [← hm, reassoc_of% h, hj']
  have h₁ : (a ≫ (cyl C P).ι) ≫ fst _ _ ≫ p = b ≫ (fullSubcategory D Q).ι := by
    simpa using h' =≫ fst _ _
  have h₂ : (a ≫ (cyl C P).ι) ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    simpa [SSet.comp_const] using h' =≫ snd _ _
  let l : T ⟶ (fullSubcategory C P : SSet.{u}) := Subcomplex.lift ((a ≫ (cyl C P).ι) ≫ fst _ _)
    (range_le_fullSubcategory_of_vertices _ _ fun t ↦ by
      refine (mem_fullSubcategory_obj_zero (localizationSubcomplexProp C P) _).1
        (a.app (op ⦋0⦌) t).property ?_
      have ht : (a.app (op ⦋0⦌) t).val.2 =
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : T ⟶ Δ[1]).app (op ⦋0⦌) t :=
        (ConcreteCategory.congr_hom (congr_app h₂ (op ⦋0⦌)) t :)
      change stdSimplex.obj₀Equiv (a.app (op ⦋0⦌) t).val.2 = 1
      rw [ht]
      rfl)
  have hl : l ≫ (fullSubcategory C P).ι = (a ≫ (cyl C P).ι) ≫ fst _ _ := Subcomplex.lift_ι _ _
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_mono (cyl C P).ι, Category.assoc, hj, reassoc_of% hl]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa [SSet.comp_const] using h₂.symm
  · rw [← cancel_mono (fullSubcategory D Q).ι, Category.assoc, hq, reassoc_of% hl, ← h₁,
      Category.assoc]

variable [C.Quasicategory] [D.Quasicategory]
  {K : C ⟶ (fullSubcategory C P : SSet.{u})}

/-- Let `p : C ⟶ D` be an inner fibration of quasicategories that restricts to a functor `q` between
the full subcategories on `P` and `Q`. Let `K` be left adjoint to the inclusion of the full
subcategory on `P`. If `p` sends every edge inverted by the objects of `P` to an edge inverted by
the objects of `Q`, then `K` sends `p`-coCartesian edges to `q`-coCartesian edges. -/
theorem isCocartesianEdge_comp_reflector [InnerFibration p]
    (hK : IsQuasicategoryLeftAdjoint K (fullSubcategory C P).ι)
    (hq : q ≫ (fullSubcategory D Q).ι = (fullSubcategory C P).ι ≫ p)
    (hpq : ∀ f ∈ arrowsInvertedBy P, f ≫ p ∈ arrowsInvertedBy Q)
    {e : (Δ[1] : SSet.{u}) ⟶ C} (he : IsCocartesianEdge p e) : IsCocartesianEdge q (e ≫ K) := by
  obtain ⟨H, h₀, h₁, hH⟩ := hK.exists_unitCylinder
  have hT := prop_edgeTarget_cylinder h₁
  have : (C ⊗ (Δ[1] : SSet.{u})).Quasicategory := quasicategory_of_innerFibration (snd _ _)
  have : (D ⊗ (Δ[1] : SSet.{u})).Quasicategory := quasicategory_of_innerFibration (snd _ _)
  have : (cyl D Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : InnerFibration (cyl C P).ι := innerFibration_fullSubcategory_ι _
  -- the map `m` of cylinders and the lift `H'` of `H` to the cylinder on `C`
  let m : (cyl C P : SSet.{u}) ⟶ (cyl D Q : SSet.{u}) :=
    fullSubcategoryMap (p ▷ (Δ[1] : SSet.{u})) _ _ fun _ hv hv' ↦ prop_map hq (hv hv')
  have hm : m ≫ (cyl D Q).ι = (cyl C P).ι ≫ p ▷ (Δ[1] : SSet.{u}) := fullSubcategoryMap_ι _ _ _ _
  have hw : IsPullback (fst C (Δ[1] : SSet.{u})) (p ▷ (Δ[1] : SSet.{u})) p (fst D Δ[1]) :=
    isPullback_fst_whiskerRight p Δ[1]
  have : InnerFibration m := by
    refine (innerFibration_iff _).2 fun _ _ i hi ↦ ?_
    have := (innerFibrations.comp_mem _ _ (mem_innerFibrations (cyl C P).ι)
      (innerFibrations.of_isPullback hw (mem_innerFibrations p))) i hi
    rw [← hm] at this
    exact hasLiftingProperty_of_comp_mono i m (cyl D Q).ι
  obtain ⟨H', hH'⟩ : ∃ H' : C ⊗ Δ[1] ⟶ (cyl C P : SSet.{u}),
      H' ≫ (cyl C P).ι = lift H (snd _ _) := by
    refine ⟨Subcomplex.lift (lift H (snd _ _)) (range_le_fullSubcategory_of_vertices _ _ ?_),
      Subcomplex.lift_ι _ _⟩
    rintro ⟨x, i⟩ hi
    obtain rfl : i = stdSimplex.obj₀Equiv.symm 1 := (Equiv.eq_symm_apply _).2 hi
    have := hT x
    rw [edgeTarget, cylinder_edge_app] at this
    exact this
  -- the edges of `H'` at the objects of `C` are coCartesian
  have hu (x : C _⦋0⦌) : IsCocartesianEdge m (lift (SSet.const x) (𝟙 _) ≫ H') := by
    let f := lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H
    have hd : Q (HomotopyCategory.mk (edgeTarget (f ≫ p))) := prop_map hq (hT x)
    have e₁ : lift (SSet.const x) (𝟙 _) ≫ H' = liftLocalizationEdge P f (hT x) := by
      rw [← cancel_mono (cyl C P).ι, liftLocalizationEdge_ι, Category.assoc, hH']
      apply CartesianMonoidalCategory.hom_ext <;> simp [f]
    have e₂ : (lift (SSet.const x) (𝟙 _) ≫ H') ≫ m = liftLocalizationEdge Q (f ≫ p) hd := by
      rw [← cancel_mono (cyl D Q).ι, liftLocalizationEdge_ι, Category.assoc, Category.assoc, hm,
        reassoc_of% hH']
      apply CartesianMonoidalCategory.hom_ext <;> simp [f]
    have e₃ : m ≫ localizationCorrespondenceProj D Q = localizationCorrespondenceProj C P := by
      change m ≫ (cyl D Q).ι ≫ snd _ _ = (cyl C P).ι ≫ snd _ _
      rw [reassoc_of% hm, CartesianMonoidalCategory.whiskerRight_snd]
    refine isCocartesianEdge_of_comp m (localizationCorrespondenceProj D Q) ?_ ?_
    · rw [e₃, e₁]
      exact (isLocalizationMorphism_iff_isCocartesianEdge P f (hT x)).1
        ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P f).2 ⟨hT x, (hH x).1⟩)
    · rw [e₂]
      exact (isLocalizationMorphism_iff_isCocartesianEdge Q (f ≫ p) hd).1
        ((isLocalizationMorphism_iff_mem_arrowsInvertedBy Q _).2 ⟨hd, hpq _ (hH x).1⟩)
  -- `e` is coCartesian at the end over `0`, hence at the end over `1`
  have a₀ : IsCocartesianEdge m (e ≫ ι₀ ≫ H') := by
    refine isCocartesianEdge_of_comp m (cyl D Q).ι ?_ (isCocartesianEdge_fullSubcategory_ι _ _)
    rw [hm, isCocartesianEdge_iff_shared]
    refine LeanFormalizations.Quasicategories.isCocartesianEdge_comp _ _ _
      ((isCocartesianEdge_iff_shared _ _).1 (isCocartesianEdge_fullSubcategory_ι _ _))
      ((isCocartesianEdge_iff_shared _ _).1 (isCocartesianEdge_of_isPullback hw _ ?_))
    simpa [reassoc_of% hH', h₀] using he
  obtain ⟨σ, σ', t₁, t₂, t₃, t₄, t₅⟩ := exists_cylinder_triangles H' e
  have a₁ : IsCocartesianEdge m (e ≫ ι₁ ≫ H') := by
    rw [← t₃, isCocartesianEdge_last_iff_long m σ (t₂ ▸ hu _), t₁,
      ← isCocartesianEdge_last_iff_long m σ' (t₄ ▸ a₀), t₅]
    exact hu _
  obtain ⟨j, hj⟩ := exists_end C P
  obtain ⟨j', hj'⟩ := exists_end D Q
  refine isCocartesianEdge_of_isPullback (isPullback_end hq hm hj hj') _ ?_
  convert a₁ using 1
  rw [← cancel_mono (cyl C P).ι]
  simp only [Category.assoc, hj, hH']
  rw [← reassoc_of% h₁]
  congr 1

/-- Let `p : C ⟶ D` be a coCartesian fibration of quasicategories that restricts to a functor `q`
between the full subcategories on `P` and `Q`. Suppose that `P` is closed under equivalences, that
the full subcategory on `P` is reflective, with reflector `K`, and that `p` sends every edge
inverted by the objects of `P` to an edge inverted by the objects of `Q`. Then `q` is a coCartesian
fibration. -/
theorem isCocartesianFibration_fullSubcategory [P.IsClosedUnderIsomorphisms]
    (hp : IsCocartesianFibration p) (hK : IsQuasicategoryLeftAdjoint K (fullSubcategory C P).ι)
    (hq : q ≫ (fullSubcategory D Q).ι = (fullSubcategory C P).ι ≫ p)
    (hpq : ∀ f ∈ arrowsInvertedBy P, f ≫ p ∈ arrowsInvertedBy Q) : IsCocartesianFibration q := by
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory D Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hiso : quasicategoryIsofibrations q := by
    refine quasicategoryIsofibrations_of_comp_mono q (fullSubcategory D Q).ι ?_
    rw [hq]
    exact quasicategoryIsofibrations.comp_mem _ _ (quasicategoryIsofibrations_fullSubcategory_ι P)
      hp.quasicategoryIsofibrations
  have := ((quasicategoryIsofibrations_iff q).1 hiso).1
  obtain ⟨_, hp'⟩ := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge q).2 ⟨this, fun g x hx ↦ ?_⟩
  -- the lift in `C`, and the square of the unit on it
  obtain ⟨f, f₁, f₂, f₃⟩ := hp' (g ≫ (fullSubcategory D Q).ι) (x ≫ (fullSubcategory C P).ι)
    (by rw [Category.assoc, ← hq, reassoc_of% hx])
  obtain ⟨H, h₀, h₁, hH⟩ := hK.exists_unitCylinder
  obtain ⟨σ, σ', t₁, t₂, t₃, t₄, t₅⟩ := exists_cylinder_triangles H f
  rw [h₀, Category.comp_id] at t₄
  rw [h₁] at t₃
  have hx₀ : P (HomotopyCategory.mk (edgeSource f)) := by
    have h : edgeSource f = (SSet.yonedaEquiv x).val := by
      have := congrArg SSet.yonedaEquiv f₁
      rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
        SSet.yonedaEquiv_comp] at this
    exact h ▸ (mem_fullSubcategory_obj_zero P _).1 (SSet.yonedaEquiv x).property
  -- the unit of the source is invertible, so the diagonal is a coCartesian edge for `q`
  have hu : IsEquivalenceEdge (stdSimplex.δ 2 ≫ σ) := by
    rw [t₂]
    exact isEquivalenceEdge_of_mem_arrowsInvertedBy (hH _).1 (by rwa [edgeSource_cylinder h₀])
      (prop_edgeTarget_cylinder h₁ _)
  have hι := ((quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1
    (quasicategoryIsofibrations_fullSubcategory_ι P)).2
  obtain ⟨a, a₁, a₂, a₃⟩ := hι x (stdSimplex.δ 2 ≫ σ)
    (by rw [← δ_one_comp_δ_one, t₁, δ_one_comp_δ_one, t₄, f₁])
    ((isIso_homMk_iff_nonempty_invStruct _).1 hu)
  obtain ⟨τ, hτ⟩ := exists_lift_triangle σ a (f ≫ K) a₂.symm (i := 0) (by decide)
    (by rw [t₃, Category.assoc])
  have τ₂ : stdSimplex.δ 2 ≫ τ = a := by
    rw [← cancel_mono (fullSubcategory C P).ι, Category.assoc, hτ, a₂]
  have τ₀ : stdSimplex.δ 0 ≫ τ = f ≫ K := by
    rw [← cancel_mono (fullSubcategory C P).ι, Category.assoc, hτ, t₃, Category.assoc]
  have hd : IsCocartesianEdge q (stdSimplex.δ 1 ≫ τ) := by
    refine (isCocartesianEdge_last_iff_long q τ ?_).1 ?_
    · rw [τ₂]
      exact isCocartesianEdge_of_isEquivalenceEdge q ((isIso_homMk_iff_nonempty_invStruct _).2 a₃)
    · rw [τ₀]
      exact isCocartesianEdge_comp_reflector hK hq hpq f₃
  -- the image of the unit of the target is invertible, so the lift can be corrected
  obtain ⟨s, hs⟩ := exists_lift_triangle (P := Q) (σ' ≫ p) g ((stdSimplex.δ 1 ≫ τ) ≫ q)
    (by rw [reassoc_of% t₄, f₂]) (i := 1) (by decide)
    (by rw [Category.assoc, hq, Category.assoc, reassoc_of% hτ, reassoc_of% t₁])
  have hv : IsEquivalenceEdge ((stdSimplex.δ 0 ≫ s) ≫ (fullSubcategory D Q).ι) := by
    rw [Category.assoc, hs, reassoc_of% t₅, ← Category.assoc]
    refine isEquivalenceEdge_of_mem_arrowsInvertedBy (hpq _ (hH _).1) ?_
      (prop_map hq (prop_edgeTarget_cylinder h₁ _))
    change Q (HomotopyCategory.mk (p.app (op ⦋0⦌) (edgeSource _)))
    rw [edgeSource_cylinder h₀]
    change Q (HomotopyCategory.mk (edgeTarget (f ≫ p)))
    rw [f₂]
    exact (mem_fullSubcategory_obj_zero Q _).1 (g.app (op ⦋0⦌) _).property
  obtain ⟨e, e₁, e₂, he⟩ := exists_isCocartesianEdge_of_isEquivalenceEdge hiso s
    (SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨Q, rfl⟩ _ hv) hd
    (by
      rw [← cancel_mono (fullSubcategory D Q).ι, Category.assoc, Category.assoc, hq,
        Category.assoc, hs, reassoc_of% hτ, reassoc_of% t₁])
  refine ⟨e, ?_, ?_, he⟩
  · rw [e₁, δ_one_comp_δ_one, τ₂, a₁]
  · rw [e₂, ← cancel_mono (fullSubcategory D Q).ι, Category.assoc, hs, reassoc_of% t₄, f₂]

end

/-- For a localization functor `L`, the edges that `L` sends to equivalences are the edges inverted
by the essential image of `L`. -/
private theorem isEquivalenceEdge_comp_iff [C.Quasicategory] {L : C ⟶ C}
    (hL : IsLocalizationEndofunctor L) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (f ≫ L) ↔ f ∈ arrowsInvertedBy (essentialImageProperty L) := by
  have hP : localObjectProperty (invertedArrows L) = essentialImageProperty L := by
    ext z
    induction z using HomotopyCategory.rec with
    | mk z => exact (isSLocalObject_iff_isLocal _ z).trans (hL.isLocal_invertedArrows_iff z)
  rw [← hP, ← sEquivalences_eq_arrowsInvertedBy, Set.mem_ofPred_eq,
    isSEquivalence_iff_isLocalEquivalence, hL.isLocalEquivalence_invertedArrows_iff]
  exact isIso_homMk_iff_nonempty_invStruct _

/-- Let `p : C ⟶ D` be a coCartesian fibration of quasicategories, and let `L` and `L'` be
localization functors on `C` and `D`. Suppose that `p` restricts to a functor `q` between the
essential images of `L` and `L'`, and that `L'` inverts `p f` whenever `L` inverts `f`. Then `L`,
as a functor to its essential image, sends `p`-coCartesian edges to `q`-coCartesian edges, and `q`
is a coCartesian fibration. -/
theorem isCocartesianFibration_essentialImage [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
    (hp : IsCocartesianFibration p) {L : C ⟶ C} {L' : D ⟶ D} (hL : IsLocalizationEndofunctor L)
    (hL' : IsLocalizationEndofunctor L')
    {q : (essentialImageSubcategory L : SSet.{u}) ⟶ (essentialImageSubcategory L' : SSet.{u})}
    (hq : q ≫ (essentialImageSubcategory L').ι = (essentialImageSubcategory L).ι ≫ p)
    (hLL' : ∀ f : (Δ[1] : SSet.{u}) ⟶ C,
      IsEquivalenceEdge (f ≫ L) → IsEquivalenceEdge ((f ≫ p) ≫ L')) :
    (∀ f : (Δ[1] : SSet.{u}) ⟶ C,
      IsCocartesianEdge p f → IsCocartesianEdge q (f ≫ toEssentialImage L)) ∧
      IsCocartesianFibration q := by
  have hK := ((localizationUnitCriterion L).out 1 2).1 hL
  have hpq (f) (hf : f ∈ arrowsInvertedBy (essentialImageProperty L)) :
      f ≫ p ∈ arrowsInvertedBy (essentialImageProperty L') :=
    (isEquivalenceEdge_comp_iff hL' _).1 (hLL' f ((isEquivalenceEdge_comp_iff hL f).2 hf))
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  exact ⟨fun f hf ↦ isCocartesianEdge_comp_reflector hK hq hpq hf,
    isCocartesianFibration_fullSubcategory hp hK hq hpq⟩

end HigherAlgebra.Localization
