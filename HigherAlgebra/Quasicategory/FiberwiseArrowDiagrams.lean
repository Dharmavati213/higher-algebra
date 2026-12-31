module

public import HigherAlgebra.Quasicategory.FiberwiseDiagramSubcategory
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Quasicategories.RepresentedMorphisms
import HigherAlgebra.Quasicategories.Triangles
import HigherAlgebra.Quasicategory.Cylinders
import HigherAlgebra.Quasicategory.FinalContraction
import HigherToposTheory.Chapter5.LeftKanExtensionComparison
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlusSheaf
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

/-!
# Diagrams of arrows with constant target

Let `K` be an ∞-category with a final object `z` and let `C` be an ∞-category. A functor `F` from
`K` to `C` gives a diagram of arrows `F(k) ⟶ F(z)` with constant target, and the arrow at `z` is an
equivalence. Conversely, let `X(k) ⟶ c` be a diagram of arrows with constant target such that the
arrow at `z` is an equivalence. Then it is equivalent to the diagram that comes from the functor
`k ↦ X(k)`. We prove that this is an equivalence between ∞-categories: the full subcategory of
`Fun(K, C)` on the functors with a property `P` is equivalent to the simplicial set of the diagrams
of shape `K` in the fibers of the target evaluation `Fun(Δ¹, C) ⟶ C` whose sources have the property
`P` and whose value at `z` is an equivalence.

The functor in one direction is given by a homotopy `H` from the identity of `K` to the constant map
with value `z`: it takes `F` to the arrows `F(H(k, t))`. The functor in the other direction takes
the sources. One composite is the identity. For the other composite let `X` be a diagram of arrows
with constant target, seen as a function `X(k, t)`. The two homotopies `X(H(k, t), min r t)` and
`X(H(k, min r t), t)` in the variable `r` start at `X(H(k, t), 0)` and at `X(k, t)`, and both end at
`X(H(k, t), t)`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.GiraudDisjointness (interval_hom_ext lift_intervalMin_const_one
  lift_intervalMin_const_zero vtx)
open HigherToposTheory.HypercoverFiniteRefinement
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open HigherToposTheory.UniversalToposSheafMorphisms (isEquivalenceEdge_const)
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

section Edges

variable {X Y K : SSet.{u}} [X.Quasicategory]

private theorem isEquivalenceEdge_iff_isIso (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsEquivalenceEdge e ↔ IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))) :=
  Quasicategories.Represents.isEquivalenceEdge_iff ⟨_, Equiv.symm_apply_apply _ _, rfl⟩

/-- An edge is an equivalence if and only if it is Cartesian and its image is an equivalence. -/
private theorem isEquivalenceEdge_iff_isCartesianEdge [Y.Quasicategory] (p : X ⟶ Y)
    [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsEquivalenceEdge e ↔ IsCartesianEdge p e ∧ IsEquivalenceEdge (e ≫ p) := by
  rw [isEquivalenceEdge_iff_isIso e, isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p]
  refine and_congr ?_ (Iff.symm ?_)
  · rw [isPCartesianEdge_iff_shared]
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, isCartesianEdge_iff_shared]
  · refine Quasicategories.Represents.isEquivalenceEdge_iff ⟨_, (Equiv.symm_apply_eq _).2 ?_, rfl⟩
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]

/-- The two outer sides and the diagonal of a square form a triangle. -/
private theorem isTriangle_diagonal {X : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    Quasicategories.IsTriangle (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ F)
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ F) (lift (𝟙 _) (𝟙 _) ≫ F) := by
  refine Quasicategories.IsTriangle.map (F := F)
    ⟨lift (stdSimplex.σ 1) (stdSimplex.σ 0), ?_, ?_, ?_⟩
  · exact CartesianMonoidalCategory.hom_ext _ _
      (interval_hom_ext fun n y k ↦ (by decide : ∀ r : Fin 2,
        (1 : Fin 2).predAbove ((2 : Fin 3).succAbove r) = r) (y k))
      (interval_hom_ext fun n y k ↦ (by decide : ∀ r : Fin 2,
        (0 : Fin 2).predAbove ((2 : Fin 3).succAbove r) = 0) (y k))
  · exact CartesianMonoidalCategory.hom_ext _ _
      (interval_hom_ext fun n y k ↦ (by decide : ∀ r : Fin 2,
        (1 : Fin 2).predAbove ((0 : Fin 3).succAbove r) = 1) (y k))
      (interval_hom_ext fun n y k ↦ (by decide : ∀ r : Fin 2,
        (0 : Fin 2).predAbove ((0 : Fin 3).succAbove r) = r) (y k))
  · exact CartesianMonoidalCategory.hom_ext _ _
      (interval_hom_ext fun n y k ↦ (by decide : ∀ r : Fin 2,
        (1 : Fin 2).predAbove ((1 : Fin 3).succAbove r) = r) (y k))
      (interval_hom_ext fun n y k ↦ (by decide : ∀ r : Fin 2,
        (0 : Fin 2).predAbove ((1 : Fin 3).succAbove r) = r) (y k))

/-- An arrow between final objects is an equivalence. -/
private theorem isEquivalenceEdge_of_isFinal (e : (Δ[1] : SSet.{u}) ⟶ X)
    (h : ∀ i : Fin 2, IsFinal X (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) :
    IsEquivalenceEdge e := by
  obtain ⟨a, ha⟩ := Quasicategories.IsArrow.exists_edge (f := e) ⟨rfl, rfl⟩
  have h' (i : Fin 2) :=
    ((SimplicialMap.isHFinal_iff_isFinal _).2 (h i)).isTerminal_homotopyCategory
  rw [← ha, EdgeClass.isEquivalenceEdge_edge_iff]
  exact isIso_of_isTerminal (h' 0).some (h' 1).some _

end Edges

/-- A property `Q` of diagrams of arrows with constant target is given by a property `P` of the
diagrams of the sources, together with the condition that the arrow at `z` is an equivalence. -/
@[expose] def IsSourceProperty {K C : SSet.{u}} (z : K _⦋0⦌) (P : (K ⟶ C) → Prop)
    (Q : (K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) → Prop) : Prop :=
  ∀ (Z : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (c : C _⦋0⦌), Z ≫ arrowEndpoint C 1 = SSet.const c →
    (Q Z ↔ P (Z ≫ arrowEndpoint C 0) ∧ IsEquivalenceEdge
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (Z.app (op ⦋0⦌) z)))

namespace fiberwiseSubdiagrams

variable {K C A : SSet.{u}} {Q : (K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) → Prop}

/-- The universal family of diagrams of arrows with constant target, as a map on the cylinder. -/
private noncomputable def family (K C : SSet.{u})
    (Q : (K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) → Prop) :
    (K ⊗ (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q : SSet.{u})) ⊗ Δ[1] ⟶ C :=
  runcurry (ev K (arrowEndpoint C 1) Q)

private theorem ι₁_family : SSet.ι₁ ≫ family K C Q = snd _ _ ≫ proj K (arrowEndpoint C 1) Q :=
  (ι₁_runcurry _).trans ev_comp

private theorem hom_ext_family {L L' : A ⟶ fiberwiseSubdiagrams K (arrowEndpoint C 1) Q}
    (k : K _⦋0⦌) (h : (K ◁ L) ▷ (Δ[1] : SSet.{u}) ≫ family K C Q =
      (K ◁ L') ▷ (Δ[1] : SSet.{u}) ≫ family K C Q) : L = L' := by
  have h' : K ◁ L ≫ ev K _ Q = K ◁ L' ≫ ev K _ Q := by
    apply runcurry_injective
    rw [runcurry_comp_left, runcurry_comp_left]
    exact h
  refine hom_ext ?_ h'
  rw [← eval_comp k, ← Category.assoc, ← Category.assoc, comp_eval, comp_eval, h']

private theorem exists_lift_family (G : (K ⊗ A) ⊗ (Δ[1] : SSet.{u}) ⟶ C) (b : A ⟶ C)
    (hb : SSet.ι₁ ≫ G = snd _ _ ≫ b)
    (hQ : ∀ a : A _⦋0⦌, Q (rcurry (lift (𝟙 K) (SSet.const a) ▷ (Δ[1] : SSet.{u}) ≫ G))) :
    ∃ L : A ⟶ fiberwiseSubdiagrams K (arrowEndpoint C 1) Q,
      (K ◁ L) ▷ (Δ[1] : SSet.{u}) ≫ family K C Q = G := by
  obtain ⟨L, hL, -⟩ := exists_lift (Q := Q) (rcurry G) b
    (by rw [← ι₁_runcurry, runcurry_rcurry, hb]) (fun a ↦ by
      convert hQ a using 1
      apply runcurry_injective
      rw [runcurry_comp_left, runcurry_rcurry, runcurry_rcurry])
  refine ⟨L, ?_⟩
  rw [family, ← runcurry_comp_left, hL, runcurry_rcurry]

/-- An edge of the diagrams of arrows is an equivalence if it is an equivalence at the sources and
at the targets of all arrows. -/
private theorem isEquivalenceEdge_of_family [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    (hQ : IsClosedUnderCartesianSources (arrowEndpoint C 1) Q) (k₀ : K _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ fiberwiseSubdiagrams K (arrowEndpoint C 1) Q)
    (h : ∀ (k : K _⦋0⦌) (i : Fin 2), IsEquivalenceEdge
      (lift (lift (SSet.const k) e) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ family K C Q)) :
    IsEquivalenceEdge e := by
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have := hp.innerFibration
  have hc := isCartesianFibration_proj hp hQ
  have := hc.innerFibration
  have : (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (proj K (arrowEndpoint C 1) Q)
  have h' (k : K _⦋0⦌) : IsEquivalenceEdge (e ≫ eval K (arrowEndpoint C 1) Q k) := by
    refine (isEquivalenceEdge_iff_pointwise _).2 fun v ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    convert h k i using 1
    rw [eval, ← Category.assoc, uncurry_natural_left, family, runcurry]
    simp only [← Category.assoc]
    congr 1
  refine (isEquivalenceEdge_iff_isCartesianEdge (proj K (arrowEndpoint C 1) Q) e).2
    ⟨(isCartesianEdge_proj_iff hp hQ e).2 fun k ↦
      ((isEquivalenceEdge_iff_isCartesianEdge (arrowEndpoint C 1) _).1 (h' k)).1, ?_⟩
  rw [← eval_comp k₀, ← Category.assoc]
  exact ((isEquivalenceEdge_iff_isCartesianEdge (arrowEndpoint C 1) _).1 (h' k₀)).2

section Contraction

variable {z : K _⦋0⦌} {P : (K ⟶ C) → Prop} (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ K)

private theorem hom_ext_elements {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : X.obj d), f.app d x = g.app d x) : f = g :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ (h d)

/-- The map `(k, a, t) ↦ (H(k, t), a)`. -/
private noncomputable def contract (A : SSet.{u}) : (K ⊗ A) ⊗ (Δ[1] : SSet.{u}) ⟶ K ⊗ A :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ H) (fst _ _ ≫ snd _ _)

/-- The map `(k, (a, r), t) ↦ (H(k, t), a, min r t)`. -/
private noncomputable def sweep₁ (A : SSet.{u}) :
    (K ⊗ (A ⊗ (Δ[1] : SSet.{u}))) ⊗ (Δ[1] : SSet.{u}) ⟶ (K ⊗ A) ⊗ Δ[1] :=
  lift (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ H) (fst _ _ ≫ snd _ _ ≫ fst _ _))
    (lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _) ≫ intervalMin)

/-- The map `(k, (a, r), t) ↦ (H(k, min r t), a, t)`. -/
private noncomputable def sweep₂ (A : SSet.{u}) :
    (K ⊗ (A ⊗ (Δ[1] : SSet.{u}))) ⊗ (Δ[1] : SSet.{u}) ⟶ (K ⊗ A) ⊗ Δ[1] :=
  lift (lift (lift (fst _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _) ≫ intervalMin) ≫ H)
      (fst _ _ ≫ snd _ _ ≫ fst _ _)) (snd _ _)

variable {H}

private theorem app_ι₀ (h₀ : SSet.ι₀ ≫ H = 𝟙 K) {d : SimplexCategoryᵒᵖ} (k : K.obj d) :
    H.app d ((SSet.ι₀ : K ⟶ _).app d k) = k :=
  ConcreteCategory.congr_hom (congr_app h₀ d) k

private theorem app_ι₁ (h₁ : SSet.ι₁ ≫ H = SSet.const z) {d : SimplexCategoryᵒᵖ} (k : K.obj d)
    {X : SSet.{u}} (x : X.obj d) :
    H.app d ((SSet.ι₁ : K ⟶ _).app d k) = (SSet.const z : X ⟶ K).app d x :=
  (ConcreteCategory.congr_hom (congr_app h₁ d) k).trans (by simp)

private theorem ι₀_contract (h₀ : SSet.ι₀ ≫ H = 𝟙 K) : SSet.ι₀ ≫ contract H A = 𝟙 _ :=
  hom_ext_elements fun _ x ↦ Prod.ext (app_ι₀ h₀ x.1) rfl

private theorem ι₁_contract (h₁ : SSet.ι₁ ≫ H = SSet.const z) :
    SSet.ι₁ ≫ contract H A = snd _ _ ≫ lift (SSet.const z) (𝟙 _) :=
  hom_ext_elements fun _ x ↦ Prod.ext (app_ι₁ h₁ x.1 x.2) rfl

private theorem const_contract (a : A _⦋0⦌) :
    lift (𝟙 K) (SSet.const a) ▷ (Δ[1] : SSet.{u}) ≫ contract H A =
      H ≫ lift (𝟙 K) (SSet.const a) :=
  hom_ext_elements fun d x ↦ Prod.ext rfl (by
    change (SSet.const a : K ⟶ A).app d x.1 = (SSet.const a : K ⟶ A).app d (H.app d x)
    simp)

private theorem const_ι₀ (a : A _⦋0⦌) : (lift (𝟙 K) (SSet.const ((SSet.ι₀ : A ⟶ _).app _ a))) =
      lift (𝟙 K) (SSet.const a) ≫ K ◁ SSet.ι₀ := by
  rw [lift_whiskerLeft, SSet.const_comp]

private theorem const_ι₁ (a : A _⦋0⦌) : (lift (𝟙 K) (SSet.const ((SSet.ι₁ : A ⟶ _).app _ a))) =
      lift (𝟙 K) (SSet.const a) ≫ K ◁ SSet.ι₁ := by
  rw [lift_whiskerLeft, SSet.const_comp]

private theorem contract_whiskerLeft {A' : SSet.{u}} (f : A ⟶ A') :
    (K ◁ f) ▷ (Δ[1] : SSet.{u}) ≫ contract H A' = contract H A ≫ K ◁ f :=
  rfl

private theorem const_lift_contract (a : A _⦋0⦌) :
    lift (𝟙 K) (SSet.const a) ▷ (Δ[1] : SSet.{u}) ≫ lift (contract H A) (snd _ _) =
      lift H (snd _ _) ≫ lift (𝟙 K) (SSet.const a) ▷ (Δ[1] : SSet.{u}) :=
  CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst, const_contract, Category.assoc, whiskerRight_fst,
      lift_fst_assoc])
    (by rw [Category.assoc, lift_snd, Category.assoc, whiskerRight_snd, lift_snd])

private theorem lift_const_const {X Y B : SSet.{u}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    lift (SSet.const x) (SSet.const y) = (SSet.const (X := B) (show (X ⊗ Y) _⦋0⦌ from (x, y))) :=
  hom_ext_elements fun _ _ ↦ rfl

private theorem edge_sweep₁ (k : K _⦋0⦌) (y : A _⦋0⦌) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (lift (SSet.const k) (intervalEdge y)) (SSet.const v) ≫ sweep₁ H A =
      lift (lift (SSet.const (H.app _ (show (K ⊗ Δ[1]) _⦋0⦌ from (k, v)))) (SSet.const y))
        (lift (𝟙 _) (SSet.const v) ≫ intervalMin) := by
  have h : lift (SSet.const k) (SSet.const v) ≫ H = (SSet.const (X := Δ[1])
      (H.app _ (show (K ⊗ Δ[1]) _⦋0⦌ from (k, v)))) := by
    rw [lift_const_const, SSet.const_comp]
  simp only [sweep₁, intervalEdge, comp_lift, comp_lift_assoc, lift_fst_assoc, lift_fst,
    lift_snd_assoc, lift_snd, h]

private theorem edge_sweep₂ (k : K _⦋0⦌) (y : A _⦋0⦌) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (lift (SSet.const k) (intervalEdge y)) (SSet.const v) ≫ sweep₂ H A =
      lift (lift (lift (SSet.const k) (lift (𝟙 _) (SSet.const v) ≫ intervalMin) ≫ H)
        (SSet.const y)) (SSet.const v) := by
  simp only [sweep₂, intervalEdge, comp_lift, comp_lift_assoc, lift_fst_assoc, lift_fst,
    lift_snd_assoc, lift_snd]

private theorem edge_sweep₁_zero (k : K _⦋0⦌) (y : A _⦋0⦌) :
    ∃ c, lift (lift (SSet.const k) (intervalEdge y)) (SSet.const (vtx 0)) ≫ sweep₁ H A =
      SSet.const c := by
  rw [edge_sweep₁, lift_intervalMin_const_zero, lift_const_const, lift_const_const]
  exact ⟨_, rfl⟩

private theorem edge_sweep₁_one (h₁ : SSet.ι₁ ≫ H = SSet.const z) (k : K _⦋0⦌) (y : A _⦋0⦌) :
    lift (lift (SSet.const k) (intervalEdge y)) (SSet.const (vtx 1)) ≫ sweep₁ H A =
      intervalEdge z ≫ lift (𝟙 K) (SSet.const y) ▷ (Δ[1] : SSet.{u}) := by
  have hk : H.app (op ⦋0⦌) (k, vtx 1) = z := (app_ι₁ h₁ k (X := K) k).trans (by simp)
  rw [edge_sweep₁, lift_intervalMin_const_one]
  change lift (lift (SSet.const (H.app (op ⦋0⦌) (k, vtx 1))) _) _ = _
  rw [hk, intervalEdge, lift_whiskerRight, comp_lift,
    Category.comp_id, SSet.comp_const]

private theorem edge_sweep₂_zero (k : K _⦋0⦌) (y : A _⦋0⦌) :
    ∃ c, lift (lift (SSet.const k) (intervalEdge y)) (SSet.const (vtx 0)) ≫ sweep₂ H A =
      SSet.const c := by
  rw [edge_sweep₂, lift_intervalMin_const_zero, lift_const_const, SSet.const_comp,
    lift_const_const, lift_const_const]
  exact ⟨_, rfl⟩

private theorem edge_sweep₂_one (k : K _⦋0⦌) (y : A _⦋0⦌) :
    lift (lift (SSet.const k) (intervalEdge y)) (SSet.const (vtx 1)) ≫ sweep₂ H A =
      (intervalEdge k ≫ H) ≫ SSet.ι₁ ≫ lift (𝟙 K) (SSet.const y) ▷ (Δ[1] : SSet.{u}) := by
  have h : SSet.ι₁ ≫ lift (𝟙 K) (SSet.const y) ▷ (Δ[1] : SSet.{u}) =
      lift (lift (𝟙 K) (SSet.const y)) (SSet.const (vtx 1)) := by
    rw [SSet.ι₁, lift_whiskerRight, Category.id_comp]
  rw [edge_sweep₂, lift_intervalMin_const_one, h, comp_lift, comp_lift, Category.comp_id,
    SSet.comp_const, SSet.comp_const, intervalEdge]

private theorem edge_contract (k : K _⦋0⦌) :
    lift (SSet.const k) (𝟙 A) ▷ (Δ[1] : SSet.{u}) ≫ contract H A =
      lift (snd _ _ ≫ intervalEdge k ≫ H) (fst _ _) := by
  have h : lift (SSet.const k) (𝟙 A) ▷ (Δ[1] : SSet.{u}) ≫
      lift (fst _ _ ≫ fst _ _) (snd _ _) = snd _ _ ≫ intervalEdge k :=
    CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.assoc, lift_fst, whiskerRight_fst_assoc, intervalEdge,
        SSet.comp_const])
      (by simp [intervalEdge])
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, contract, lift_fst, lift_fst, ← Category.assoc, h, Category.assoc]
  · rw [Category.assoc, contract, lift_snd, lift_snd, whiskerRight_fst_assoc, lift_snd,
      Category.comp_id]

private theorem ι₀_sweep₁ : (K ◁ SSet.ι₀) ▷ (Δ[1] : SSet.{u}) ≫ sweep₁ H A =
    contract H A ≫ SSet.ι₀ :=
  hom_ext_elements fun _ _ ↦ Prod.ext rfl
    (SSet.stdSimplex.ext _ _ fun _ ↦ min_eq_left (Fin.zero_le _))

private theorem ι₁_sweep₁ : (K ◁ SSet.ι₁) ▷ (Δ[1] : SSet.{u}) ≫ sweep₁ H A =
    lift (contract H A) (snd _ _) :=
  hom_ext_elements fun _ _ ↦ Prod.ext rfl
    (SSet.stdSimplex.ext _ _ fun _ ↦ min_eq_right (Fin.le_last _))

private theorem ι₁_sweep₂ : (K ◁ SSet.ι₁) ▷ (Δ[1] : SSet.{u}) ≫ sweep₂ H A =
    lift (contract H A) (snd _ _) :=
  hom_ext_elements fun d _ ↦ Prod.ext (Prod.ext (congrArg (H.app d) (Prod.ext rfl
    (SSet.stdSimplex.ext _ _ fun _ ↦ min_eq_right (Fin.le_last _)))) rfl) rfl

private theorem ι₀_sweep₂ (h₀ : SSet.ι₀ ≫ H = 𝟙 K) :
    (K ◁ SSet.ι₀) ▷ (Δ[1] : SSet.{u}) ≫ sweep₂ H A = 𝟙 _ :=
  hom_ext_elements fun d x ↦ Prod.ext (Prod.ext ((congrArg (H.app d) (Prod.ext rfl
    (SSet.stdSimplex.ext _ _ fun _ ↦ min_eq_left (Fin.zero_le _)))).trans
      (app_ι₀ h₀ x.1.1)) rfl) rfl

/-- The targets of the first homotopy do not depend on the vertex of `K`. -/
private theorem target_sweep₁ (h₁ : SSet.ι₁ ≫ H = SSet.const z) : SSet.ι₁ ≫ sweep₁ H A =
    snd _ _ ≫ lift (lift (SSet.const z) (fst _ _)) (snd _ _) :=
  hom_ext_elements fun _ x ↦ Prod.ext (Prod.ext (app_ι₁ h₁ x.1 x.2.1) rfl)
    (SSet.stdSimplex.ext _ _ fun _ ↦ min_eq_left (Fin.le_last _))

private theorem target_sweep₂ : SSet.ι₁ ≫ sweep₂ H A =
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _) ≫ SSet.ι₁ :=
  hom_ext_elements fun d _ ↦ Prod.ext (Prod.ext (congrArg (H.app d) (Prod.ext rfl
    (SSet.stdSimplex.ext _ _ fun _ ↦ min_eq_left (Fin.le_last _)))) rfl) rfl

/-- The conditions on `Q` and `P` in terms of cylinders. -/
private theorem prop_rcurry_iff
    (hQ : IsSourceProperty z P Q)
    {Y : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} {c : C _⦋0⦌} (h : SSet.ι₁ ≫ Y = SSet.const c) :
    Q (rcurry Y) ↔ P (SSet.ι₀ ≫ Y) ∧ IsEquivalenceEdge (intervalEdge z ≫ Y) := by
  rw [hQ (rcurry Y) c (by rw [← ι₁_runcurry, runcurry_rcurry, h]), ← ι₀_runcurry, runcurry_rcurry,
    rcurry_app]

/-- The diagram of arrows that belongs to a vertex. -/
private noncomputable def diagram
    (y : (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q : SSet.{u}) _⦋0⦌) :
    K ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
  lift (𝟙 K) (SSet.const y) ▷ (Δ[1] : SSet.{u}) ≫ family K C Q

private theorem prop_diagram (y : (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q : SSet.{u}) _⦋0⦌) :
    Q (rcurry (diagram y)) := by
  convert prop_ev y using 1
  apply runcurry_injective
  rw [runcurry_rcurry, runcurry_comp_left]
  rfl

private theorem ι₁_diagram (y : (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q : SSet.{u}) _⦋0⦌) :
    SSet.ι₁ ≫ diagram y =
      SSet.const ((proj K (arrowEndpoint C 1) Q).app (op ⦋0⦌) y) := by
  have : SSet.ι₁ ≫ diagram y =
      lift (𝟙 K) (SSet.const y) ≫ SSet.ι₁ ≫ family K C Q := rfl
  rw [this, ι₁_family, lift_snd_assoc, SSet.const_comp]

section Equivalence

variable [K.Quasicategory] [C.Quasicategory]

/-- The composite of a functor with the contraction. -/
private theorem prop_contraction (hz : IsFinal K z)
    (h₀ : SSet.ι₀ ≫ H = 𝟙 K) (h₁ : SSet.ι₁ ≫ H = SSet.const z)
    (hQ : IsSourceProperty z P Q) :
    IsEquivalenceEdge (intervalEdge z ≫ H) ∧
      (∀ F : K ⟶ C, P F → Q (rcurry (H ≫ F))) ∧
      ∀ (Y : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) (c : C _⦋0⦌), SSet.ι₁ ≫ Y = SSet.const c →
        Q (rcurry Y) → Q (rcurry (lift H (snd _ _) ≫ Y)) := by
  have he : IsEquivalenceEdge (intervalEdge z ≫ H) := by
    refine isEquivalenceEdge_of_isFinal _ fun i ↦ ?_
    rw [app_intervalEdge]
    fin_cases i
    · exact (app_ι₀ h₀ z).symm ▸ hz
    · exact (app_ι₁ h₁ z (X := K) z).symm ▸ (by simpa using hz)
  refine ⟨he, fun F hF ↦ ?_, fun Y c hY hQY ↦ ?_⟩
  · refine (prop_rcurry_iff hQ (c := F.app _ z) ?_).2 ⟨?_, ?_⟩
    · rw [← Category.assoc, h₁, SSet.const_comp]
    · rwa [← Category.assoc, h₀, Category.id_comp]
    · rw [← Category.assoc]
      exact isEquivalenceEdge_comp he F
  · have hY' := (prop_rcurry_iff hQ hY).1 hQY
    have e₀ : SSet.ι₀ ≫ lift H (snd _ _) = SSet.ι₀ := by
      rw [comp_lift, h₀]; rfl
    have e₁ : SSet.ι₁ ≫ lift H (snd _ _) = SSet.const z ≫ SSet.ι₁ := by
      rw [comp_lift, h₁]; rfl
    refine (prop_rcurry_iff hQ (c := c) ?_).2 ⟨?_, ?_⟩
    · rw [← Category.assoc, e₁, Category.assoc, hY]
      simp
    · rw [← Category.assoc, e₀]
      exact hY'.1
    · have ht := isTriangle_diagonal ((intervalEdge z ≫ H) ▷ (Δ[1] : SSet.{u}) ≫ Y)
      refine ht.isEquivalenceEdge_comp ?_ ?_
      · exact isEquivalenceEdge_comp he (SSet.ι₀ ≫ Y)
      · have hv : (intervalEdge z ≫ H).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = z := by
          rw [app_intervalEdge]
          exact (app_ι₁ h₁ z (X := K) z).trans (by simp)
        rw [← Category.assoc, lift_whiskerRight, SSet.const_comp, hv]
        exact hY'.2

omit [K.Quasicategory] [C.Quasicategory] in
private theorem edge_family {B : SSet.{u}} (k : K _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ B)
    (L : B ⟶ fiberwiseSubdiagrams K (arrowEndpoint C 1) Q) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (lift (SSet.const k) (e ≫ L)) (SSet.const v) ≫ family K C Q =
      lift (lift (SSet.const k) e) (SSet.const v) ≫ (K ◁ L) ▷ (Δ[1] : SSet.{u}) ≫
        family K C Q := by
  rw [← Category.assoc, lift_whiskerRight, lift_whiskerLeft]

/-- The endomorphism of the diagrams of arrows that replaces the arrows by the values of the sources
on the contraction is equivalent to the identity. -/
private theorem functionSpaceIsoClass_eq_id (hz : IsFinal K z)
    (h₀ : SSet.ι₀ ≫ H = 𝟙 K) (h₁ : SSet.ι₁ ≫ H = SSet.const z)
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    (hcl : IsClosedUnderCartesianSources (arrowEndpoint C 1) Q)
    (hQ : IsSourceProperty z P Q)
    (Θ : (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q : SSet.{u}) ⟶
      fiberwiseSubdiagrams K (arrowEndpoint C 1) Q)
    (hΘ : (K ◁ Θ) ▷ (Δ[1] : SSet.{u}) ≫ family K C Q =
      contract H _ ≫ SSet.ι₀ ≫ family K C Q) :
    functionSpaceIsoClass Θ = functionSpaceIsoClass (𝟙 _) := by
  obtain ⟨-, hF, hD⟩ := prop_contraction hz h₀ h₁ hQ
  obtain ⟨L₁, hL₁⟩ := exists_lift_family (Q := Q) (sweep₁ H _ ≫ family K C Q)
    (lift (lift (SSet.const z) (fst _ _)) (snd _ _) ≫ family K C Q)
    (by rw [← Category.assoc, target_sweep₁ h₁, Category.assoc])
    (forall_vertex_cylinder (fun y ↦ by
      rw [const_ι₀, comp_whiskerRight, Category.assoc, ← Category.assoc (_ ▷ _) (sweep₁ H _),
        ι₀_sweep₁, Category.assoc, ← Category.assoc, const_contract, Category.assoc]
      exact hF _ ((prop_rcurry_iff hQ (ι₁_diagram y)).1 (prop_diagram y)).1) (fun y ↦ by
      rw [const_ι₁, comp_whiskerRight, Category.assoc, ← Category.assoc (_ ▷ _) (sweep₁ H _),
        ι₁_sweep₁, ← Category.assoc, const_lift_contract, Category.assoc]
      exact hD _ _ (ι₁_diagram y) (prop_diagram y)))
  obtain ⟨L₂, hL₂⟩ := exists_lift_family (Q := Q) (sweep₂ H _ ≫ family K C Q)
    (fst _ _ ≫ proj K (arrowEndpoint C 1) Q)
    (by
      rw [← Category.assoc, target_sweep₂, Category.assoc, ι₁_family, lift_snd_assoc,
        Category.assoc])
    (forall_vertex_cylinder (fun y ↦ by
      rw [const_ι₀, comp_whiskerRight, Category.assoc, ← Category.assoc (_ ▷ _) (sweep₂ H _),
        ι₀_sweep₂ h₀, Category.id_comp]
      exact prop_diagram y) (fun y ↦ by
      rw [const_ι₁, comp_whiskerRight, Category.assoc, ← Category.assoc (_ ▷ _) (sweep₂ H _),
        ι₁_sweep₂, ← Category.assoc, const_lift_contract, Category.assoc]
      exact hD _ _ (ι₁_diagram y) (prop_diagram y)))
  have e₁ : SSet.ι₀ ≫ L₁ = Θ := by
    refine hom_ext_family z ?_
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, hL₁,
      ← Category.assoc, ι₀_sweep₁, hΘ, Category.assoc]
  have e₂ : SSet.ι₁ ≫ L₁ = SSet.ι₁ ≫ L₂ := by
    refine hom_ext_family z ?_
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, hL₁,
      ← Category.assoc, ι₁_sweep₁, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      Category.assoc, hL₂, ← Category.assoc, ι₁_sweep₂]
  have e₃ : SSet.ι₀ ≫ L₂ = 𝟙 _ := by
    refine hom_ext_family z ?_
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, hL₂,
      ← Category.assoc, ι₀_sweep₂ h₀]
    simp
  have q₁ (y) : IsEquivalenceEdge (intervalEdge y ≫ L₁) := by
    refine isEquivalenceEdge_of_family hp hcl z _ fun k i ↦ ?_
    rw [edge_family, hL₁, ← Category.assoc]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · obtain ⟨c, hc⟩ := edge_sweep₁_zero (H := H) k y
      rw [hc, SSet.const_comp]
      exact isEquivalenceEdge_const _
    · rw [edge_sweep₁_one h₁, Category.assoc]
      exact ((prop_rcurry_iff hQ (ι₁_diagram y)).1 (prop_diagram y)).2
  have q₂ (y) : IsEquivalenceEdge (intervalEdge y ≫ L₂) := by
    refine isEquivalenceEdge_of_family hp hcl z _ fun k i ↦ ?_
    rw [edge_family, hL₂, ← Category.assoc]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · obtain ⟨c, hc⟩ := edge_sweep₂_zero (H := H) k y
      rw [hc, SSet.const_comp]
      exact isEquivalenceEdge_const _
    · have h : (SSet.ι₁ ≫ lift (𝟙 K) (SSet.const y) ▷ (Δ[1] : SSet.{u})) ≫ family K C Q =
          SSet.const ((proj K (arrowEndpoint C 1) Q).app (op ⦋0⦌) y) := ι₁_diagram y
      rw [edge_sweep₂_one, Category.assoc, h, SSet.comp_const]
      exact isEquivalenceEdge_const _
  have : (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q : SSet.{u}).Quasicategory := by
    have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
    have := (isCartesianFibration_proj hp hcl).innerFibration
    exact quasicategory_of_innerFibration (proj K (arrowEndpoint C 1) Q)
  have a₁ := LeftKanExtensionComparison.areHomotopic_of_forall_isIsoAt q₁
  have a₂ := LeftKanExtensionComparison.areHomotopic_of_forall_isIsoAt q₂
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at a₁ a₂
  rw [← e₁, a₁, e₂, ← a₂, e₃]

omit [K.Quasicategory] [C.Quasicategory] in
/-- The sources of the diagrams of arrows. -/
private theorem exists_sources
    (hQ : IsSourceProperty z P Q)
    (T : ((ihom K).obj C).Subcomplex)
    (hT : ∀ {A : SSet.{u}} (f : A ⟶ (ihom K).obj C), Subcomplex.range f ≤ T ↔
      ∀ a : A _⦋0⦌, P (lift (𝟙 K) (SSet.const a) ≫ uncurry f)) :
    ∃ Ψ : (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q : SSet.{u}) ⟶ T,
      K ◁ Ψ ≫ uncurry T.ι = SSet.ι₀ ≫ family K C Q := by
  have hr : Subcomplex.range (curry (SSet.ι₀ ≫ family K C Q)) ≤ T := by
    refine (hT _).2 fun y ↦ ?_
    rw [uncurry_curry]
    exact ((prop_rcurry_iff hQ (ι₁_diagram y)).1 (prop_diagram y)).1
  exact ⟨Subcomplex.lift _ hr, by rw [← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry]⟩

/-- The values of functors on the contraction. -/
private theorem exists_values (hz : IsFinal K z)
    (h₀ : SSet.ι₀ ≫ H = 𝟙 K) (h₁ : SSet.ι₁ ≫ H = SSet.const z)
    (hQ : IsSourceProperty z P Q)
    (T : ((ihom K).obj C).Subcomplex)
    (hT : ∀ {A : SSet.{u}} (f : A ⟶ (ihom K).obj C), Subcomplex.range f ≤ T ↔
      ∀ a : A _⦋0⦌, P (lift (𝟙 K) (SSet.const a) ≫ uncurry f)) :
    ∃ Φ : (T : SSet.{u}) ⟶ fiberwiseSubdiagrams K (arrowEndpoint C 1) Q,
      (K ◁ Φ) ▷ (Δ[1] : SSet.{u}) ≫ family K C Q = contract H T ≫ uncurry T.ι := by
  obtain ⟨-, hF, -⟩ := prop_contraction hz h₀ h₁ hQ
  exact exists_lift_family (Q := Q) (contract H T ≫ uncurry T.ι)
    (lift (SSet.const z) (𝟙 _) ≫ uncurry T.ι)
    (by rw [← Category.assoc, ι₁_contract h₁, Category.assoc])
    (fun X ↦ by
      rw [← Category.assoc, const_contract, Category.assoc]
      exact hF _ ((hT T.ι).1 (by rintro _ _ ⟨x, rfl⟩; exact x.2) X))

/-- Let `z` be a final vertex of `K` and let `α` be an arrow from `s` to `z`. Let `Q` be a property
of diagrams of arrows with constant target that is given by the property `P` of the sources and by
the condition that the arrow at `z` is an equivalence. Then the diagrams with the property `Q` are
equivalent to the full subcategory `T` of `Fun(K, C)` on the functors with the property `P`. Under
the equivalence the evaluation at `s` is the restriction of functors along `α`. -/
theorem exists_categoricalEquivalences_of_isFinal (hz : IsFinal K z)
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    (hcl : IsClosedUnderCartesianSources (arrowEndpoint C 1) Q)
    (hQ : IsSourceProperty z P Q)
    (α : (Δ[1] : SSet.{u}) ⟶ K) (hα : α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = z)
    (T : ((ihom K).obj C).Subcomplex) [(T : SSet.{u}).Quasicategory]
    (hT : ∀ {A : SSet.{u}} (f : A ⟶ (ihom K).obj C), Subcomplex.range f ≤ T ↔
      ∀ a : A _⦋0⦌, P (lift (𝟙 K) (SSet.const a) ≫ uncurry f)) :
    ∃ Φ : (T : SSet.{u}) ⟶ fiberwiseSubdiagrams K (arrowEndpoint C 1) Q,
      categoricalEquivalences Φ ∧
        Φ ≫ eval K (arrowEndpoint C 1) Q (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          T.ι ≫ (pre α).app C := by
  obtain ⟨H, h₀, h₁, hHα⟩ := exists_contraction_of_isFinal hz α hα
  obtain ⟨Φ, hΦ⟩ := exists_values hz h₀ h₁ hQ T hT
  obtain ⟨Ψ, hΨ⟩ := exists_sources hQ T hT
  have hΦΨ : Φ ≫ Ψ = 𝟙 _ := by
    rw [← cancel_mono T.ι]
    apply uncurry_injective
    rw [Category.assoc, uncurry_natural_left, uncurry_natural_left, hΨ, Category.id_comp]
    have : K ◁ Φ ≫ SSet.ι₀ ≫ family K C Q =
      SSet.ι₀ ≫ (K ◁ Φ) ▷ (Δ[1] : SSet.{u}) ≫ family K C Q := rfl
    rw [this, hΦ, ← Category.assoc, ι₀_contract h₀, Category.id_comp]
  have hΨΦ := functionSpaceIsoClass_eq_id hz h₀ h₁ hp hcl hQ (Ψ ≫ Φ) (by
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, hΦ, ← hΨ,
      ← Category.assoc, contract_whiskerLeft, Category.assoc])
  have : (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q : SSet.{u}).Quasicategory := by
    have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
    have := (isCartesianFibration_proj hp hcl).innerFibration
    exact quasicategory_of_innerFibration (proj K (arrowEndpoint C 1) Q)
  refine ⟨Φ, (categoricalEquivalences_iff_exists_inverse Φ).2 ⟨Ψ, by rw [hΦΨ], hΨΦ⟩, ?_⟩
  apply runcurry_injective
  rw [comp_eval, runcurry_comp_left, runcurry_comp_left, runcurry_comp_pre]
  change _ ≫ (K ◁ Φ) ▷ (Δ[1] : SSet.{u}) ≫ family K C Q = _
  rw [hΦ, runcurry, ← Category.assoc, ← Category.assoc]
  congr 1
  refine (edge_contract _).trans ?_
  rw [hHα]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

end Equivalence

end Contraction

end fiberwiseSubdiagrams

end HigherAlgebra.Quasicategory
