module

public import HigherAlgebra.Quasicategory.FiberwiseDiagramSubcategory
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Quasicategory.ArrowTargetPullback
import HigherAlgebra.Quasicategory.FinalContraction
import HigherToposTheory.Chapter6.FunctorFamilies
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
`X(H(k, t), t)`. The sources `X(k, 0)` do not depend on `r`. To see that these are homotopies in the
∞-category of diagrams, we regard a diagram of arrows with constant target as an arrow of
`Fun(K, C)` whose target is a constant diagram.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.HypercoverFiniteRefinement
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open HigherToposTheory.UniversalToposSheafMorphisms (isEquivalenceEdge_const)
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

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

private theorem contract_whiskerLeft {A' : SSet.{u}} (f : A ⟶ A') :
    (K ◁ f) ▷ (Δ[1] : SSet.{u}) ≫ contract H A' = contract H A ≫ K ◁ f :=
  rfl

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

/-- The sources of the first homotopy are constant. -/
private theorem source_sweep₁ (h₀ : SSet.ι₀ ≫ H = 𝟙 K) :
    SSet.ι₀ ≫ sweep₁ H A = K ◁ fst _ _ ≫ SSet.ι₀ :=
  hom_ext_elements fun _ x ↦ Prod.ext (Prod.ext (app_ι₀ h₀ x.1) rfl)
    (SSet.stdSimplex.ext _ _ fun _ ↦ min_eq_right (Fin.zero_le _))

/-- The sources of the second homotopy are constant. -/
private theorem source_sweep₂ (h₀ : SSet.ι₀ ≫ H = 𝟙 K) :
    SSet.ι₀ ≫ sweep₂ H A = K ◁ fst _ _ ≫ SSet.ι₀ :=
  hom_ext_elements fun d x ↦ Prod.ext (Prod.ext (by
    refine Eq.trans ?_ (app_ι₀ h₀ x.1)
    exact congrArg (H.app d) (Prod.ext rfl
      (SSet.stdSimplex.ext _ _ fun _ ↦ min_eq_right (Fin.zero_le _)))) rfl) rfl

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

/-- The composite of a functor with the contraction. -/
private theorem prop_contraction [K.Quasicategory] (hz : IsFinal K z)
    (h₀ : SSet.ι₀ ≫ H = 𝟙 K) (h₁ : SSet.ι₁ ≫ H = SSet.const z)
    (hQ : IsSourceProperty z P Q) (F : K ⟶ C) (hF : P F) : Q (rcurry (H ≫ F)) := by
  refine (prop_rcurry_iff hQ (c := F.app _ z) ?_).2 ⟨?_, ?_⟩
  · rw [← Category.assoc, h₁, SSet.const_comp]
  · rwa [← Category.assoc, h₀, Category.id_comp]
  · rw [← Category.assoc]
    refine isEquivalenceEdge_comp (isEquivalenceEdge_of_isFinal ?_ ?_) F
    · rw [app_intervalEdge]
      exact (app_ι₀ h₀ z).symm ▸ hz
    · rw [app_intervalEdge]
      exact (app_ι₁ h₁ z (X := K) z).symm ▸ (by simpa using hz)

/-- A map to the diagrams of arrows with constant target is determined by its cylinder. -/
private theorem hom_ext_cylinder (k₀ : K _⦋0⦌) {f g : A ⟶ fiberwiseDiagrams K (arrowEndpoint C 1)}
    (h : runcurry (uncurry (f ≫ fiberwiseDiagrams.ι K _)) =
      runcurry (uncurry (g ≫ fiberwiseDiagrams.ι K _))) : f = g := by
  have h₁ := uncurry_injective (runcurry_injective h)
  refine pullback.hom_ext h₁ ?_
  change _ ≫ fiberwiseDiagrams.proj K _ = _ ≫ fiberwiseDiagrams.proj K _
  rw [← fiberwiseDiagrams.ι_evalAtVertex_comp k₀]
  simpa only [Category.assoc] using congrArg (· ≫ evalAtVertex k₀ _ ≫ arrowEndpoint C 1) h₁

/-- A cylinder of diagrams of arrows whose sources are constant and whose targets are equivalences
is a homotopy. We see the diagrams as arrows of `Fun(K, C)` whose targets are constant diagrams. -/
private theorem exists_areHomotopic_of_cylinder [C.Quasicategory]
    (S : (K ⊗ (A ⊗ (Δ[1] : SSet.{u}))) ⊗ (Δ[1] : SSet.{u}) ⟶ C) (T : A ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (w : SSet.ι₁ ≫ S = snd _ _ ≫ T) (hS : ∃ F, SSet.ι₀ ≫ S = K ◁ fst _ _ ≫ F)
    (hT : ∀ y, IsEquivalenceEdge (intervalEdge y ≫ T)) :
    ∃ f g : A ⟶ fiberwiseDiagrams K (arrowEndpoint C 1), AreHomotopic f g ∧
      runcurry (uncurry (f ≫ fiberwiseDiagrams.ι K _)) =
        (K ◁ SSet.ι₀) ▷ (Δ[1] : SSet.{u}) ≫ S ∧
      runcurry (uncurry (g ≫ fiberwiseDiagrams.ι K _)) =
        (K ◁ SSet.ι₁) ▷ (Δ[1] : SSet.{u}) ≫ S := by
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  let κ : C ⟶ (ihom K).obj C := curry (snd K C)
  let G := runcurry (pullback.fst (arrowEndpoint ((ihom K).obj C) 1) κ)
  have hG : SSet.ι₁ ≫ G = pullback.snd (arrowEndpoint ((ihom K).obj C) 1) κ ≫ κ :=
    (ι₁_runcurry _).trans pullback.condition
  obtain ⟨r, hr, -⟩ := fiberwiseDiagrams.exists_lift (K := K) (p := arrowEndpoint C 1)
    (rcurry ((α_ K (arrowTargetPullback κ) Δ[1]).hom ≫ uncurry G)) (pullback.snd _ _) (by
      rw [← ι₁_runcurry, runcurry_rcurry]
      change K ◁ SSet.ι₁ ≫ uncurry G = _
      rw [← uncurry_natural_left, hG, uncurry_natural_left, uncurry_curry, whiskerLeft_snd])
  let S' : (A ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C :=
    curry ((α_ K _ _).inv ≫ S)
  have w' : SSet.ι₁ ≫ S' = T ≫ κ := by
    rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_snd, ← w]
    rfl
  have key (j : A ⟶ A ⊗ (Δ[1] : SSet.{u})) :
      runcurry (uncurry (((j ≫ liftCylinder S' T w') ≫ r) ≫ fiberwiseDiagrams.ι K _)) =
        (K ◁ j) ▷ (Δ[1] : SSet.{u}) ≫ S := by
    rw [Category.assoc, hr, uncurry_natural_left, uncurry_curry, runcurry_comp_left,
      runcurry_rcurry]
    change (α_ K A Δ[1]).hom ≫ K ◁ ((j ≫ liftCylinder S' T w') ▷ (Δ[1] : SSet.{u})) ≫
      uncurry G = _
    rw [← uncurry_natural_left, ← runcurry_comp_left, Category.assoc, liftCylinder_fst,
      runcurry_comp_left, runcurry_rcurry, uncurry_natural_left, uncurry_curry]
    rfl
  refine ⟨_, _, (areHomotopic_liftCylinder κ w' (fun y ↦ ?_) hT).comp_right r, key _, key _⟩
  obtain ⟨F, hF⟩ := hS
  have : SSet.ι₀ ≫ S' = fst _ _ ≫ curry F := by
    rw [← curry_natural_left, ← curry_natural_left, ← hF]
    rfl
  rw [this, ← Category.assoc, intervalEdge, lift_fst, SSet.const_comp]
  exact isEquivalenceEdge_const _

/-- The endomorphism of the diagrams of arrows that replaces the arrows by the values of the sources
on the contraction is equivalent to the identity. -/
private theorem areHomotopic_id [C.Quasicategory]
    (h₀ : SSet.ι₀ ≫ H = 𝟙 K) (h₁ : SSet.ι₁ ≫ H = SSet.const z)
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    (hQ : IsSourceProperty z P Q)
    (Θ : (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q : SSet.{u}) ⟶
      fiberwiseSubdiagrams K (arrowEndpoint C 1) Q)
    (hΘ : (K ◁ Θ) ▷ (Δ[1] : SSet.{u}) ≫ family K C Q =
      contract H _ ≫ SSet.ι₀ ≫ family K C Q) :
    AreHomotopic Θ (𝟙 _) := by
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have := (fiberwiseDiagrams.isCartesianFibration_proj (K := K) hp).innerFibration
  have := quasicategory_of_innerFibration (fiberwiseDiagrams.proj K (arrowEndpoint C 1))
  obtain ⟨f₁, g₁, h, hf₁, hg₁⟩ := exists_areHomotopic_of_cylinder (sweep₁ H _ ≫ family K C Q)
    (lift (lift (SSet.const z) (fst _ _)) (snd _ _) ≫ family K C Q)
    (by rw [← Category.assoc, target_sweep₁ h₁, Category.assoc])
    ⟨_, by rw [← Category.assoc, source_sweep₁ h₀, Category.assoc]⟩ fun y ↦ by
      convert ((prop_rcurry_iff hQ (ι₁_diagram y)).1 (prop_diagram y)).2 using 1
      rw [diagram, ← Category.assoc, ← Category.assoc]
      congr 1
  obtain ⟨f₂, g₂, h', hf₂, hg₂⟩ := exists_areHomotopic_of_cylinder (sweep₂ H _ ≫ family K C Q)
    (fst _ _ ≫ proj K (arrowEndpoint C 1) Q)
    (by rw [← Category.assoc, target_sweep₂, Category.assoc, ι₁_family, lift_snd_assoc,
      Category.assoc])
    ⟨_, by rw [← Category.assoc, source_sweep₂ h₀, Category.assoc]⟩ fun y ↦ by
      rw [← Category.assoc, intervalEdge, lift_fst, SSet.const_comp]
      exact isEquivalenceEdge_const _
  have hL (L : (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q : SSet.{u}) ⟶
      fiberwiseSubdiagrams K (arrowEndpoint C 1) Q) : runcurry (uncurry ((L ≫
        (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q).ι) ≫ fiberwiseDiagrams.ι K _)) =
          (K ◁ L) ▷ (Δ[1] : SSet.{u}) ≫ family K C Q := by
    rw [Category.assoc, uncurry_natural_left, runcurry_comp_left]
    rfl
  have e₀ : f₁ = Θ ≫ (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q).ι := hom_ext_cylinder z (by
    rw [hf₁, hL, hΘ, ← Category.assoc, ι₀_sweep₁, Category.assoc])
  have e₁ : g₁ = g₂ := hom_ext_cylinder z (by
    rw [hg₁, hg₂, ← Category.assoc, ← Category.assoc, ι₁_sweep₁, ι₁_sweep₂])
  have e₂ : f₂ = 𝟙 _ ≫ (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q).ι := hom_ext_cylinder z (by
    rw [hf₂, hL, ← Category.assoc, ι₀_sweep₂ h₀]
    simp)
  refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
  rw [← e₀, ← e₂]
  exact h.trans (e₁ ▸ h'.symm)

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
private theorem exists_values [K.Quasicategory] (hz : IsFinal K z)
    (h₀ : SSet.ι₀ ≫ H = 𝟙 K) (h₁ : SSet.ι₁ ≫ H = SSet.const z)
    (hQ : IsSourceProperty z P Q)
    (T : ((ihom K).obj C).Subcomplex)
    (hT : ∀ {A : SSet.{u}} (f : A ⟶ (ihom K).obj C), Subcomplex.range f ≤ T ↔
      ∀ a : A _⦋0⦌, P (lift (𝟙 K) (SSet.const a) ≫ uncurry f)) :
    ∃ Φ : (T : SSet.{u}) ⟶ fiberwiseSubdiagrams K (arrowEndpoint C 1) Q,
      (K ◁ Φ) ▷ (Δ[1] : SSet.{u}) ≫ family K C Q = contract H T ≫ uncurry T.ι := by
  have hF := prop_contraction hz h₀ h₁ hQ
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
theorem exists_categoricalEquivalences_of_isFinal [K.Quasicategory] [C.Quasicategory]
    (hz : IsFinal K z)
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
  have hΨΦ := areHomotopic_id h₀ h₁ hp hQ (Ψ ≫ Φ) (by
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, hΦ, ← hΨ,
      ← Category.assoc, contract_whiskerLeft, Category.assoc])
  have : (fiberwiseSubdiagrams K (arrowEndpoint C 1) Q : SSet.{u}).Quasicategory := by
    have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
    have := (isCartesianFibration_proj hp hcl).innerFibration
    exact quasicategory_of_innerFibration (proj K (arrowEndpoint C 1) Q)
  refine ⟨Φ, (categoricalEquivalences_iff_exists_inverse Φ).2 ⟨Ψ, by rw [hΦΨ],
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hΨΦ⟩, ?_⟩
  apply runcurry_injective
  rw [comp_eval, runcurry_comp_left, runcurry_comp_left, runcurry_comp_pre]
  change _ ≫ (K ◁ Φ) ▷ (Δ[1] : SSet.{u}) ≫ family K C Q = _
  rw [hΦ, runcurry, ← Category.assoc, ← Category.assoc]
  congr 1
  refine (edge_contract _).trans ?_
  rw [hHα]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

end Contraction

end fiberwiseSubdiagrams

end HigherAlgebra.Quasicategory
