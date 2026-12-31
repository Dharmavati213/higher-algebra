module

public import HASpec.Ch04.S07.S04.I016
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
import HigherToposTheory.Chapter1.CoherentRealizationUniverseLift
import all HigherToposTheory.Chapter7.ToposShape.HomotopyBicategory
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherAlgebra.Quasicategories.AdjointableSquarePasting
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter3.CatInfinityTriangles
import all HigherToposTheory.Chapter4.IdempotentCoherence
import HigherToposTheory.Chapter5.RealizedCoherentBoundary
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import HigherToposTheory.Chapter7.ProperGeometricMorphismStability

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory.CoherentNerveBoundaryFillers
open HigherToposTheory.RealizedCoherentBoundary
open LeanFormalizations.Quasicategories HigherAlgebra.Quasicategories
open scoped Simplicial

universe u v

namespace HABook

private theorem map_map_apply {X : SSet.{v}} {n m k : SimplexCategoryᵒᵖ}
    (α : n ⟶ m) (β : m ⟶ k) (x : X.obj n) :
    X.map β (X.map α x) = X.map (α ≫ β) x := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

private theorem map_id_apply {X : SSet.{v}} {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    X.map (𝟙 n) x = x := by
  rw [CategoryTheory.Functor.map_id]
  rfl

private theorem intervalEndomorphismCases (θ : ⦋1⦌ ⟶ ⦋1⦌) :
    θ = 𝟙 _ ∨ θ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 ∨
      θ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 := by
  have hm : θ.toOrderHom 0 ≤ θ.toOrderHom 1 := θ.toOrderHom.monotone (by decide)
  obtain ⟨a, ha⟩ : ∃ a, θ.toOrderHom 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, θ.toOrderHom 1 = b := ⟨_, rfl⟩
  rw [ha, hb] at hm
  fin_cases a <;> fin_cases b
  · right; left
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext x
    fin_cases x
    exacts [ha, hb]
  · left
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext x
    fin_cases x
    exacts [ha, hb]
  · exact absurd hm (by decide)
  · right; right
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext x
    fin_cases x
    exacts [ha, hb]

/-- The simplices whose restrictions along every edge satisfy `P`. -/
private def edgeSubcomplex {X : SSet.{v}} (P : X _⦋1⦌ → Prop) : X.Subcomplex where
  obj n := {x | ∀ θ : ⦋1⦌ ⟶ n.unop, P (X.map θ.op x)}
  map α x hx θ := by
    simpa only [op_comp, Quiver.Hom.op_unop, ← map_map_apply] using hx (θ ≫ α.unop)

private theorem existsUnique_edgeSubcategory {X : SSet.{v}} (V : X _⦋0⦌ → Prop)
    (P : X _⦋1⦌ → Prop)
    (hdeg : ∀ x, P (X.σ 0 x) ↔ V x)
    (hends : ∀ e, P e → V (X.δ 1 e) ∧ V (X.δ 0 e))
    (hcomp : ∀ τ : X _⦋2⦌, P (X.δ 2 τ) → P (X.δ 0 τ) → P (X.δ 1 τ)) :
    ∃! A : X.Subcomplex,
      ((∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n),
        x ∈ A.obj n ↔ ∀ θ : ⦋1⦌ ⟶ n.unop, X.map θ.op x ∈ A.obj (op ⦋1⦌)) ∧
        (∀ τ : X _⦋2⦌, X.δ 2 τ ∈ A.obj (op ⦋1⦌) →
          X.δ 0 τ ∈ A.obj (op ⦋1⦌) → X.δ 1 τ ∈ A.obj (op ⦋1⦌))) ∧
      (∀ x, x ∈ A.obj (op ⦋0⦌) ↔ V x) ∧ ∀ e, e ∈ A.obj (op ⦋1⦌) ↔ P e := by
  let A := edgeSubcomplex P
  have h₁ (e : X _⦋1⦌) : e ∈ A.obj (op ⦋1⦌) ↔ P e := by
    change (∀ θ : ⦋1⦌ ⟶ ⦋1⦌, P (X.map θ.op e)) ↔ P e
    constructor
    · intro h
      simpa only [op_id, map_id_apply] using h (𝟙 _)
    · intro he θ
      rcases intervalEndomorphismCases θ with rfl | rfl | rfl
      · simpa only [op_id, map_id_apply] using he
      · rw [op_comp, ← map_map_apply]
        exact (hdeg _).2 (hends _ he).1
      · rw [op_comp, ← map_map_apply]
        exact (hdeg _).2 (hends _ he).2
  have h₀ (x : X _⦋0⦌) : x ∈ A.obj (op ⦋0⦌) ↔ V x := by
    change (∀ θ : ⦋1⦌ ⟶ ⦋0⦌, P (X.map θ.op x)) ↔ V x
    refine ⟨fun h ↦ (hdeg x).1 (h (SimplexCategory.σ 0)), fun hx θ ↦ ?_⟩
    have hθ : θ = SimplexCategory.σ 0 := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      exact @Subsingleton.elim (Fin 1) inferInstance _ _
    subst θ
    exact (hdeg x).2 hx
  have hA (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
      x ∈ A.obj n ↔ ∀ θ : ⦋1⦌ ⟶ n.unop, X.map θ.op x ∈ A.obj (op ⦋1⦌) :=
    forall_congr' fun θ ↦ (h₁ (X.map θ.op x)).symm
  refine ⟨A, ⟨⟨hA, fun τ h₂ h₀ ↦ (h₁ _).2 (hcomp τ ((h₁ _).1 h₂) ((h₁ _).1 h₀))⟩, h₀, h₁⟩, ?_⟩
  rintro B ⟨⟨hB, _⟩, _, hB₁⟩
  ext n x
  exact (hB n x).trans ((forall_congr' fun θ ↦ (hB₁ _).trans (h₁ _).symm).trans (hA n x).symm)

private theorem functionSpace_face {S X : SSet.{v}} {n : ℕ}
    (q : S ⊗ (Δ[n + 1] : SSet.{v}) ⟶ X) (i : Fin (n + 2)) :
    ((ihom S).obj X).δ i (SSet.yonedaEquiv (curry q)) =
      SSet.yonedaEquiv (curry (S ◁ stdSimplex.δ i ≫ q)) := by
  rw [curry_natural_left]
  exact SSet.yonedaEquiv_naturality (SimplexCategory.δ i) (curry q)

private theorem functionSpace_degeneracy {S X : SSet.{v}} (F : S ⟶ X) :
    ((ihom S).obj X).σ 0 (functionSpaceVertexEquiv S X F) =
      SSet.yonedaEquiv (curry (fst S (Δ[1] : SSet.{v}) ≫ F)) := by
  change ((ihom S).obj X).map (SimplexCategory.σ 0).op
      (SSet.yonedaEquiv (curry (fst S (Δ[0] : SSet.{v}) ≫ F))) = _
  rw [SSet.yonedaEquiv_naturality, ← curry_natural_left,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem functionSpace_edge_faces {S X : SSet.{v}}
    (q : S ⊗ (Δ[1] : SSet.{v}) ⟶ X) :
    ((ihom S).obj X).δ 1 (SSet.yonedaEquiv (curry q)) =
        functionSpaceVertexEquiv S X (SSet.ι₀ ≫ q) ∧
      ((ihom S).obj X).δ 0 (SSet.yonedaEquiv (curry q)) =
        functionSpaceVertexEquiv S X (SSet.ι₁ ≫ q) := by
  have h₀ : S ◁ stdSimplex.δ (1 : Fin 2) = fst S Δ[0] ≫ SSet.ι₀ := by
    ext : 1
    · simp
    · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₀_snd, SSet.comp_const,
        stdSimplex.δ_one_eq_const, SSet.comp_const]
  have h₁ : S ◁ stdSimplex.δ (0 : Fin 2) = fst S Δ[0] ≫ SSet.ι₁ := by
    ext : 1
    · simp
    · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₁_snd, SSet.comp_const,
        stdSimplex.δ_zero_eq_const, SSet.comp_const]
  constructor
  · rw [functionSpace_face, h₀, Category.assoc]
    rfl
  · rw [functionSpace_face, h₁, Category.assoc]
    rfl

private theorem existsUnique_diagramSubcategory {S X : SSet.{v}}
    (R : ((Δ[1] : SSet.{v}) ⟶ X) → Prop)
    (Q : ((Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X) → Prop)
    (hidentity : ∀ f, R f → Q (fst (Δ[1] : SSet.{v}) Δ[1] ≫ f))
    (hpaste : ∀ p : (Δ[1] : SSet.{v}) ⊗ Δ[2] ⟶ X,
      Q (Δ[1] ◁ stdSimplex.δ 2 ≫ p) → Q (Δ[1] ◁ stdSimplex.δ 0 ≫ p) →
        Q (Δ[1] ◁ stdSimplex.δ 1 ≫ p)) :
    ∃! A : ((ihom S).obj X).Subcomplex,
      ((∀ (n : SimplexCategoryᵒᵖ) (x : ((ihom S).obj X).obj n),
        x ∈ A.obj n ↔ ∀ θ : ⦋1⦌ ⟶ n.unop, ((ihom S).obj X).map θ.op x ∈ A.obj (op ⦋1⦌)) ∧
        (∀ τ : ((ihom S).obj X) _⦋2⦌, ((ihom S).obj X).δ 2 τ ∈ A.obj (op ⦋1⦌) →
          ((ihom S).obj X).δ 0 τ ∈ A.obj (op ⦋1⦌) → ((ihom S).obj X).δ 1 τ ∈ A.obj (op ⦋1⦌))) ∧
      (∀ F : S ⟶ X, functionSpaceVertexEquiv S X F ∈ A.obj (op ⦋0⦌) ↔
        ∀ e : (Δ[1] : SSet.{v}) ⟶ S, R (e ≫ F)) ∧
      ∀ q : S ⊗ (Δ[1] : SSet.{v}) ⟶ X, SSet.yonedaEquiv (curry q) ∈ A.obj (op ⦋1⦌) ↔
        (∀ e : (Δ[1] : SSet.{v}) ⟶ S, R (e ≫ SSet.ι₀ ≫ q)) ∧
          (∀ e : (Δ[1] : SSet.{v}) ⟶ S, R (e ≫ SSet.ι₁ ≫ q)) ∧
          ∀ e : (Δ[1] : SSet.{v}) ⟶ S, Q (e ▷ (Δ[1] : SSet.{v}) ≫ q) := by
  let X' := (ihom S).obj X
  let F := functionSpaceVertexEquiv S X
  let E (n : ℕ) : (S ⊗ (Δ[n] : SSet.{v}) ⟶ X) ≃ (X' _⦋n⦌) :=
    ((ihom.adjunction S).homEquiv Δ[n] X).trans SSet.yonedaEquiv
  let V (x : X' _⦋0⦌) := ∀ e : (Δ[1] : SSet.{v}) ⟶ S, R (e ≫ F.symm x)
  let P (a : X' _⦋1⦌) := V (X'.δ 1 a) ∧ V (X'.δ 0 a) ∧
    ∀ e : (Δ[1] : SSet.{v}) ⟶ S, Q (e ▷ (Δ[1] : SSet.{v}) ≫ (E 1).symm a)
  have hvertex (f : S ⟶ X) : V (F f) ↔ ∀ e : (Δ[1] : SSet.{v}) ⟶ S, R (e ≫ f) := by
    simp only [V, Equiv.symm_apply_apply]
  have hedge (q : S ⊗ (Δ[1] : SSet.{v}) ⟶ X) :
      P (E 1 q) ↔
        (∀ e : (Δ[1] : SSet.{v}) ⟶ S, R (e ≫ SSet.ι₀ ≫ q)) ∧
          (∀ e : (Δ[1] : SSet.{v}) ⟶ S, R (e ≫ SSet.ι₁ ≫ q)) ∧
          ∀ e : (Δ[1] : SSet.{v}) ⟶ S, Q (e ▷ (Δ[1] : SSet.{v}) ≫ q) := by
    obtain ⟨h₀, h₁⟩ := functionSpace_edge_faces q
    change (V (X'.δ 1 (SSet.yonedaEquiv (curry q))) ∧
      V (X'.δ 0 (SSet.yonedaEquiv (curry q))) ∧ _) ↔ _
    rw [h₀, h₁]
    change (V (F _) ∧ V (F _) ∧ _) ↔ _
    rw [hvertex, hvertex]
    simp only [Equiv.symm_apply_apply]
  have hdeg (x : X' _⦋0⦌) : P (X'.σ 0 x) ↔ V x := by
    obtain ⟨f, rfl⟩ := F.surjective x
    rw [hvertex]
    have he : X'.σ 0 (F f) = E 1 (fst S (Δ[1] : SSet.{v}) ≫ f) :=
      functionSpace_degeneracy f
    rw [he, hedge]
    simp only [SSet.ι₀_fst_assoc, SSet.ι₁_fst_assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc]
    exact ⟨And.left, fun h ↦ ⟨h, h, fun e ↦ hidentity (e ≫ f) (h e)⟩⟩
  have hcomp (τ : X' _⦋2⦌) : P (X'.δ 2 τ) → P (X'.δ 0 τ) → P (X'.δ 1 τ) := by
    obtain ⟨p, rfl⟩ := (E 2).surjective τ
    have hf (i : Fin 3) : X'.δ i (E 2 p) = E 1 (S ◁ stdSimplex.δ i ≫ p) :=
      functionSpace_face p i
    simp only [hf, hedge]
    rintro ⟨h₀, -, h₂⟩ ⟨-, h₁, h₃⟩
    refine ⟨?_, ?_, fun e ↦ hpaste (e ▷ (Δ[2] : SSet.{v}) ≫ p) ?_ ?_⟩
    · have h : SSet.ι₀ ≫ S ◁ stdSimplex.δ (1 : Fin 3) =
          SSet.ι₀ ≫ S ◁ stdSimplex.δ (2 : Fin 3) := by
        ext : 1
        · simp
        · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            ι₀_snd_assoc, SSet.const_comp]
          rfl
      intro e
      simpa only [Category.assoc, ← reassoc_of% h] using h₀ e
    · have h : SSet.ι₁ ≫ S ◁ stdSimplex.δ (1 : Fin 3) =
          SSet.ι₁ ≫ S ◁ stdSimplex.δ (0 : Fin 3) := by
        ext : 1
        · simp
        · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            ι₁_snd_assoc, SSet.const_comp]
          rfl
      intro e
      simpa only [Category.assoc, ← reassoc_of% h] using h₁ e
    · rw [← Category.assoc, whisker_exchange]
      exact h₂ e
    · rw [← Category.assoc, whisker_exchange]
      exact h₃ e
  obtain ⟨A, hA, hu⟩ := existsUnique_edgeSubcategory V P hdeg (fun _ h ↦ ⟨h.1, h.2.1⟩) hcomp
  refine ⟨A, ⟨hA.1, fun f ↦ (hA.2.1 (F f)).trans (hvertex f),
    fun q ↦ (hA.2.2 (E 1 q)).trans (hedge q)⟩, ?_⟩
  rintro B ⟨hB, hv, he⟩
  apply hu B
  refine ⟨hB, ?_, ?_⟩
  · intro x
    obtain ⟨f, rfl⟩ := F.surjective x
    exact (hv f).trans (hvertex f).symm
  · intro a
    obtain ⟨q, rfl⟩ := (E 1).surjective a
    exact (he q).trans (hedge q).symm

section CatInfinity

local instance (C : SmallQuasicategory.{u}) : C.1.Quasicategory := C.2

private def Triangle {C₀ C₁ C₂ : SmallQuasicategory.{u}} (τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    (f : C₀.1 ⟶ C₁.1) (g : C₁.1 ⟶ C₂.1) (k : C₀.1 ⟶ C₂.1) (h : SSet.Homotopy k (f ≫ g)) : Prop :=
  ∃ (hf : boundary.ι 2 ≫ (boundary 2).ι ≫ τ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val)
    (hg : boundary.ι 0 ≫ (boundary 2).ι ≫ τ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val)
    (hk : boundary.ι 1 ≫ (boundary 2).ι ≫ τ = ((catInfinity.edgeEquiv C₀ C₂).symm k).val),
    (catInfinity.homInclusion C₀ C₂).app (op ⦋1⦌)
        (catInfinity.twoSimplexEquiv _ hf hg hk ⟨τ, rfl⟩).edge =
      (simplicialULiftExpComparison.{u, u + 1} C₀.1 C₂.1).app (op ⦋1⦌)
        (ULift.up (SSet.yonedaEquiv (curry h.h)))
private def Represents {C D C' D' : SmallQuasicategory.{u}}
    (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}) {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1}
    {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1}
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) : Prop :=
  ∃ (k : C.1 ⟶ D'.1) (h₁ : SSet.Homotopy k (G ≫ V)) (h₂ : SSet.Homotopy k (U ≫ G')),
    Triangle (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ σ) G V k h₁ ∧
    Triangle (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ σ) U G' k h₂ ∧
    natTransHom h₁ ≫ α.hom = natTransHom h₂

private def AdjointableEdge (left : Bool) (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    Prop :=
  catInfinity.EdgeSatisfies
    (fun C D G ↦ ∃ F : D.1 ⟶ C.1,
      if left then IsQuasicategoryLeftAdjoint F G else IsQuasicategoryLeftAdjoint G F) e

private def AdjointableSquare (left : Bool)
    (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}) : Prop :=
  ∃ (C D C' D' : SmallQuasicategory.{u}) (G : C.1 ⟶ D.1) (U : C.1 ⟶ C'.1)
    (V : D.1 ⟶ D'.1) (G' : C'.1 ⟶ D'.1)
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
      Represents s α ∧ if left then LeftAdjointable α else RightAdjointable α

private theorem adjointableDiagrams_of_squareClosure
    (hidentity : ∀ (left : Bool) f, AdjointableEdge left f →
      AdjointableSquare left (fst (Δ[1] : SSet.{u + 1}) Δ[1] ≫ f))
    (hpaste : ∀ (left : Bool) (p : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u}),
      AdjointableSquare left (Δ[1] ◁ stdSimplex.δ 2 ≫ p) →
      AdjointableSquare left (Δ[1] ◁ stdSimplex.δ 0 ≫ p) →
      AdjointableSquare left (Δ[1] ◁ stdSimplex.δ 1 ≫ p)) :
    HASpec.adjointableDiagrams.{u} := by
  intro S
  constructor
  · exact existsUnique_diagramSubcategory (AdjointableEdge true) (AdjointableSquare true)
      (hidentity true) (hpaste true)
  · exact existsUnique_diagramSubcategory (AdjointableEdge false) (AdjointableSquare false)
      (hidentity false) (hpaste false)

private theorem triangle_exists_homotopy {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    (τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    (f : C₀.1 ⟶ C₁.1) (g : C₁.1 ⟶ C₂.1) (k : C₀.1 ⟶ C₂.1)
    (hf : stdSimplex.δ 2 ≫ τ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val)
    (hg : stdSimplex.δ 0 ≫ τ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val)
    (hk : stdSimplex.δ 1 ≫ τ = ((catInfinity.edgeEquiv C₀ C₂).symm k).val) :
    ∃ h : SSet.Homotopy k (f ≫ g), Triangle τ f g k h ∧ IsIso (natTransHom h) := by
  let b := (boundary 2).ι ≫ τ
  have hf' : boundary.ι 2 ≫ b = ((catInfinity.edgeEquiv C₀ C₁).symm f).val := by
    simpa only [b, ← Category.assoc, boundary.ι_ι] using hf
  have hg' : boundary.ι 0 ≫ b = ((catInfinity.edgeEquiv C₁ C₂).symm g).val := by
    simpa only [b, ← Category.assoc, boundary.ι_ι] using hg
  have hk' : boundary.ι 1 ≫ b = ((catInfinity.edgeEquiv C₀ C₂).symm k).val := by
    simpa only [b, ← Category.assoc, boundary.ι_ι] using hk
  let t := catInfinity.twoSimplexEquiv b hf' hg' hk' ⟨τ, rfl⟩
  let A := (ihom C₀.1).obj C₂.1
  let E := (catInfinity.homIsoULiftEquivalenceCore C₀ C₂).hom ≫
      SSet.uliftFunctor.map (equivalenceCore A).ι
  let L := simplicialULiftExpComparison.{u, u + 1} C₀.1 C₂.1
  have hE : E ≫ L = catInfinity.homInclusion C₀ C₂ := by
    rw [Category.assoc]
    exact catInfinity.homIsoULiftEquivalenceCore_hom_comp C₀ C₂
  let _ : IsIso L := isIso_simplicialULiftExpComparison _ _
  have hinj : Function.Injective (L.app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  have hv (f' : C₀.1 ⟶ C₂.1) :
      E.app (op ⦋0⦌) ((catInfinity.homVertexEquiv C₀ C₂).symm f') =
        ULift.up (functionSpaceVertexEquiv C₀.1 C₂.1 f') := by
    apply hinj
    rw [simplicialULiftExpComparison_vertex]
    rw [← NatTrans.comp_app_apply, hE, catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply]
    rfl
  let e : A.Edge (functionSpaceVertexEquiv _ _ k) (functionSpaceVertexEquiv _ _ (f ≫ g)) :=
    ⟨(E.app _ t.edge).down,
      congrArg ULift.down (((t.map E).src_eq).trans (hv k)),
      congrArg ULift.down (((t.map E).tgt_eq).trans (hv (f ≫ g)))⟩
  let e' := e.ofEq
    (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ k).symm
    (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ (f ≫ g)).symm
  let h := functorSimplicialSetEdgeEquiv k (f ≫ g) e'
  have hh : SSet.yonedaEquiv (curry h.h) = e.edge := by
    change SSet.yonedaEquiv (curry (uncurry (SSet.yonedaEquiv.symm e.edge))) = e.edge
    rw [curry_uncurry, Equiv.apply_symm_apply]
  refine ⟨h, ⟨hf', hg', hk', ?_⟩, ?_⟩
  · change (catInfinity.homInclusion C₀ C₂).app (op ⦋1⦌) t.edge = L.app _ _
    rw [hh, ← hE]
    rfl
  · have he : IsIso (SSet.HomotopyCategory.homMk e) :=
      (edge_mem_equivalenceCore_iff_isIso_homMk e).1
        ((catInfinity.homIsoULiftEquivalenceCore C₀ C₂).hom.app (op ⦋1⦌) t.edge).down.prop
    have hhom : natTransHom h = SSet.HomotopyCategory.homMk e := by
      unfold natTransHom
      apply congrArg SSet.HomotopyCategory.homMk
      apply Edge.ext
      exact hh
    rwa [hhom]

set_option maxHeartbeats 600000 in
private theorem triangle_degenerate_class {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {k : C₀.1 ⟶ C₂.1}
    {h : SSet.Homotopy k (f ≫ g)} (ht : Triangle τ f g k h)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) (i : Fin 2)
    (hτ : τ = stdSimplex.σ i ≫ e) (hk : k = f ≫ g) :
    natTransHom h = eqToHom (congrArg functorHomotopyObj hk) := by
  obtain ⟨hf, hg, hl, ht⟩ := ht
  let b := (boundary 2).ι ≫ τ
  let t : CoherentNerveBoundaryFillers.NerveFillers b := ⟨τ, rfl⟩
  let w := catInfinity.twoSimplexEquiv b hf hg hl t
  have h₀ : (boundaryAdjunct b).obj (boundaryVertex 1 0) = C₀ :=
    catInfinity.boundaryObj_eq (i := 2) (j := 0) b hf
  have h₂ : (boundaryAdjunct b).obj (boundaryVertex 1 2) = C₂ :=
    catInfinity.boundaryObj_eq (i := 0) (j := 1) b hg
  have hHom : CoherentNerveBoundaryFillers.endpointHom b = (C₀ ⟶[SSet.{u + 1}] C₂) := by
    change ((boundaryAdjunct b).obj (boundaryVertex 1 0) ⟶[SSet.{u + 1}]
      (boundaryAdjunct b).obj (boundaryVertex 1 2)) = _
    rw [h₀, h₂]
    rfl
  obtain ⟨htHom, hpath⟩ := coherentNerveTriangleEdge_path b t
  have hconst : ∃ a, coherentNerveTrianglePath τ = SSet.const a := by
    rw [hτ]
    exact coherentNerveTrianglePath_degenerate e i
  obtain ⟨a, ha⟩ := hconst
  have heq : SSet.yonedaEquiv.symm w.edge =
      SSet.yonedaEquiv.symm (coherentNerveTriangleEdge b t).edge ≫ eqToHom hHom := by
    have hw := catInfinity.twoSimplexEquiv_apply_edge b hf hg hl t hHom
    change w.edge = _ at hw
    have he : (coherentNerveTriangleEdge b t).edge =
        SSet.yonedaEquiv (simplicialIntervalCubeIso.hom ≫
          (CoherentNerveBoundaryFillers.fillerEquiv b t).val) := rfl
    rw [← he] at hw
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hw
  have hwConst : SSet.yonedaEquiv.symm w.edge =
      SSet.const ((eqToHom (htHom.trans hHom)).app (op ⦋0⦌) a) := by
    rw [heq, hpath]
    change (coherentNerveTrianglePath τ ≫ eqToHom htHom) ≫ eqToHom hHom = _
    rw [ha, Category.assoc, eqToHom_trans, SSet.const_comp]
  let A := (ihom C₀.1).obj C₂.1
  let E := (catInfinity.homIsoULiftEquivalenceCore C₀ C₂).hom ≫
    SSet.uliftFunctor.map (equivalenceCore A).ι
  let L := simplicialULiftExpComparison.{u, u + 1} C₀.1 C₂.1
  have hE : E ≫ L = catInfinity.homInclusion C₀ C₂ := by
    rw [Category.assoc]
    exact catInfinity.homIsoULiftEquivalenceCore_hom_comp C₀ C₂
  let _ : IsIso L := isIso_simplicialULiftExpComparison _ _
  have hinj : Function.Injective (L.app (op ⦋1⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  have hh : E.app (op ⦋1⦌) w.edge = ULift.up (SSet.yonedaEquiv (curry h.h)) := by
    apply hinj
    rw [← NatTrans.comp_app_apply, hE]
    exact ht
  let z := (E.app (op ⦋0⦌) ((eqToHom (htHom.trans hHom)).app (op ⦋0⦌) a)).down
  have hz : SSet.yonedaEquiv (curry h.h) = (Edge.id z).edge := by
    have hm := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm w.edge) E
    rw [Equiv.apply_symm_apply, hwConst, SSet.const_comp, yonedaEquiv_const_path] at hm
    exact congrArg ULift.down (hh.symm.trans hm.symm)
  have hz' : functionSpaceVertexEquiv _ _ k = z := by
    have hsrc := (natTransEdge h).src_eq
    change A.δ 1 (SSet.yonedaEquiv (curry h.h)) = _ at hsrc
    rw [hz, (Edge.id z).src_eq] at hsrc
    exact hsrc.symm
  subst k
  have H : natTransEdge h = Edge.id (functionSpaceVertexEquiv _ _ (f ≫ g)) := by
    apply Edge.ext
    exact hz.trans (congrArg (fun z' ↦ (Edge.id z').edge) hz'.symm)
  unfold natTransHom
  rw [H, HomotopyCategory.homMk_id, eqToHom_refl]

set_option maxHeartbeats 500000 in
private theorem adjointableSquare_identity (left : Bool)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) (he : AdjointableEdge left e) :
    AdjointableSquare left (fst (Δ[1] : SSet.{u + 1}) Δ[1] ≫ e) := by
  let C := catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e))
  let D := catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e))
  let e' : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) D := ⟨e, rfl, rfl⟩
  let G := catInfinity.edgeEquiv C D e'
  have hG : ((catInfinity.edgeEquiv C D).symm G).val = e :=
    congrArg Subtype.val ((catInfinity.edgeEquiv C D).symm_apply_apply e')
  have hC : ((catInfinity.edgeEquiv C C).symm (𝟙 C.1)).val =
      SSet.const (catInfinity.vertexEquiv.symm C) := by
    rw [← catInfinity.edgeEquiv_constantNerveEdge, Equiv.symm_apply_apply]
    rfl
  have hD : ((catInfinity.edgeEquiv D D).symm (𝟙 D.1)).val =
      SSet.const (catInfinity.vertexEquiv.symm D) := by
    rw [← catInfinity.edgeEquiv_constantNerveEdge, Equiv.symm_apply_apply]
    rfl
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) ≫ e =
      SSet.const (catInfinity.vertexEquiv.symm C) := by
    rw [SSet.const_comp]
    congr 1
    simp only [C, Equiv.symm_apply_apply, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
  have hd : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) ≫ e =
      SSet.const (catInfinity.vertexEquiv.symm D) := by
    rw [SSet.const_comp]
    congr 1
    simp only [D, Equiv.symm_apply_apply, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
  have d₂s₁ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      𝟙 (Δ[1] : SSet.{u + 1}) := by decide
  have d₁s₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      𝟙 (Δ[1] : SSet.{u + 1}) := by decide
  have d₀s₁ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) := by decide
  have d₂s₀ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) := by decide
  have d₁s₀ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      𝟙 (Δ[1] : SSet.{u + 1}) := by decide
  have d₀s₀ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      𝟙 (Δ[1] : SSet.{u + 1}) := by decide
  obtain ⟨a, ha, -⟩ := triangle_exists_homotopy (stdSimplex.σ 1 ≫ e) G (𝟙 D.1) G
    (by rw [← Category.assoc, d₂s₁, Category.id_comp, hG])
    (by rw [← Category.assoc, d₀s₁, hd, hD])
    (by rw [← Category.assoc, d₁s₁, Category.id_comp, hG])
  obtain ⟨b, hb, -⟩ := triangle_exists_homotopy (stdSimplex.σ 0 ≫ e) (𝟙 C.1) G G
    (by rw [← Category.assoc, d₂s₀, hc, hC])
    (by rw [← Category.assoc, d₀s₀, Category.id_comp, hG])
    (by rw [← Category.assoc, d₁s₀, Category.id_comp, hG])
  refine ⟨C, D, C, D, G, 𝟙 C.1, 𝟙 D.1, G, identitySquare G, ⟨G, a, b, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [← Category.assoc, CartesianMonoidalCategory.lift_fst] using ha
  · simpa only [← Category.assoc, CartesianMonoidalCategory.lift_fst] using hb
  · rw [triangle_degenerate_class ha e 1 rfl (Category.comp_id G).symm,
      triangle_degenerate_class hb e 0 rfl (Category.id_comp G).symm]
    change eqToHom (congrArg functorHomotopyObj (Category.comp_id G).symm) ≫
      eqToHom (congrArg functorHomotopyObj ((Category.comp_id G).trans (Category.id_comp G).symm)) =
      eqToHom (congrArg functorHomotopyObj (Category.id_comp G).symm)
    rw [eqToHom_trans]
  · have h := he C D e' rfl
    cases left
    · exact rightAdjointable_identitySquare h
    · exact leftAdjointable_identitySquare h

private theorem triangle_class_unique {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {k : C₀.1 ⟶ C₂.1}
    {a b : SSet.Homotopy k (f ≫ g)}
    (ha : Triangle τ f g k a) (hb : Triangle τ f g k b) :
    natTransHom a = natTransHom b := by
  obtain ⟨hf, hg, hk, ha⟩ := ha
  obtain ⟨hf', hg', hk', hb⟩ := hb
  let L := simplicialULiftExpComparison.{u, u + 1} C₀.1 C₂.1
  let _ : IsIso L := isIso_simplicialULiftExpComparison _ _
  have hinj : Function.Injective (L.app (op ⦋1⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  have h := hinj (ha.symm.trans hb)
  apply natTransHom_congr
  exact curry_injective (SSet.yonedaEquiv.injective (congrArg ULift.down h))

private def productEdge {m n : ℕ} {i i' : Fin (m + 1)} {j j' : Fin (n + 1)}
    (hi : i ≤ i') (hj : j ≤ j') : (Δ[1] : SSet.{v}) ⟶ Δ[m] ⊗ Δ[n] :=
  lift (stdSimplex.map (SimplexCategory.mkOfLe i i' hi))
    (stdSimplex.map (SimplexCategory.mkOfLe j j' hj))

private noncomputable def gridObj {m n : ℕ}
    (p : (Δ[m] : SSet.{u + 1}) ⊗ Δ[n] ⟶ catInfinity.{u})
    (i : Fin (m + 1)) (j : Fin (n + 1)) : SmallQuasicategory.{u} :=
  catInfinity.vertexEquiv (p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j))

set_option backward.isDefEq.respectTransparency false in
private noncomputable def gridEdge {m n : ℕ}
    (p : (Δ[m] : SSet.{u + 1}) ⊗ Δ[n] ⟶ catInfinity.{u})
    {i i' : Fin (m + 1)} {j j' : Fin (n + 1)} (hi : i ≤ i') (hj : j ≤ j') :
    CoherentNerveEdge (show catInfinitySimplicial.{u} from gridObj p i j) (gridObj p i' j') := by
  refine ⟨productEdge hi hj ≫ p, ?_, ?_⟩
  · change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ productEdge hi hj ≫ p)) = _
    have h : stdSimplex.δ (1 : Fin 2) ≫ productEdge hi hj =
        (SSet.const (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) :
          (Δ[0] : SSet.{u + 1}) ⟶ Δ[m] ⊗ Δ[n]) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl)
    rw [← Category.assoc, h, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  · change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ productEdge hi hj ≫ p)) = _
    have h : stdSimplex.δ (0 : Fin 2) ≫ productEdge hi hj =
        (SSet.const (stdSimplex.obj₀Equiv.symm i', stdSimplex.obj₀Equiv.symm j') :
          (Δ[0] : SSet.{u + 1}) ⟶ Δ[m] ⊗ Δ[n]) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl)
    rw [← Category.assoc, h, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl

private noncomputable def gridFunctor {m n : ℕ}
    (p : (Δ[m] : SSet.{u + 1}) ⊗ Δ[n] ⟶ catInfinity.{u})
    {i i' : Fin (m + 1)} {j j' : Fin (n + 1)} (hi : i ≤ i') (hj : j ≤ j') :
    (gridObj p i j).1 ⟶ (gridObj p i' j').1 :=
  catInfinity.edgeEquiv _ _ (gridEdge p hi hj)

private theorem gridFunctor_edge {m n : ℕ}
    (p : (Δ[m] : SSet.{u + 1}) ⊗ Δ[n] ⟶ catInfinity.{u})
    {i i' : Fin (m + 1)} {j j' : Fin (n + 1)} (hi : i ≤ i') (hj : j ≤ j') :
    ((catInfinity.edgeEquiv (gridObj p i j) (gridObj p i' j')).symm (gridFunctor p hi hj)).val =
      productEdge hi hj ≫ p := by
  rw [gridFunctor, Equiv.symm_apply_apply]
  rfl

private theorem square_exists_comparison
    (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}) :
    ∃ α : functorHomotopyObj
        (gridFunctor s (by decide : (0 : Fin 2) ≤ 1) (le_refl 0) ≫
          gridFunctor s (le_refl 1) (by decide : (0 : Fin 2) ≤ 1)) ≅
      functorHomotopyObj (gridFunctor s (le_refl 0) (by decide : (0 : Fin 2) ≤ 1) ≫
        gridFunctor s (by decide : (0 : Fin 2) ≤ 1) (le_refl 1)),
      Represents s α := by
  let G := gridFunctor s (by decide : (0 : Fin 2) ≤ 1) (le_refl 0)
  let U := gridFunctor s (le_refl 0) (by decide : (0 : Fin 2) ≤ 1)
  let V := gridFunctor s (le_refl 1) (by decide : (0 : Fin 2) ≤ 1)
  let G' := gridFunctor s (by decide : (0 : Fin 2) ≤ 1) (le_refl 1)
  let k := gridFunctor s (by decide : (0 : Fin 2) ≤ 1) (by decide : (0 : Fin 2) ≤ 1)
  have leg {i i' j j' : Fin 2} {hi : i ≤ i'} {hj : j ≤ j'} {d : Fin 3} {a b : Fin 2}
      (h : stdSimplex.δ d ≫ lift (stdSimplex.σ a) (stdSimplex.σ b) =
        (productEdge hi hj : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1])) :
      stdSimplex.δ d ≫ lift (stdSimplex.σ a) (stdSimplex.σ b) ≫ s =
        ((catInfinity.edgeEquiv (gridObj s i j) (gridObj s i' j')).symm
          (gridFunctor s hi hj)).val := by
    rw [gridFunctor_edge, ← Category.assoc, h]
  obtain ⟨h₁, ht₁, hi₁⟩ := triangle_exists_homotopy
    (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ s) G V k
    (leg (by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)))
    (leg (by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)))
    (leg (by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)))
  obtain ⟨h₂, ht₂, hi₂⟩ := triangle_exists_homotopy
    (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ s) U G' k
    (leg (by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)))
    (leg (by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)))
    (leg (by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)))
  let a := asIso (natTransHom h₁)
  let b := asIso (natTransHom h₂)
  refine ⟨a.symm ≪≫ b, k, h₁, h₂, ht₁, ht₂, ?_⟩
  change a.hom ≫ a.inv ≫ b.hom = b.hom
  exact a.hom_inv_id_assoc _

private theorem eq_gridEndpoints {C D C' D' : SmallQuasicategory.{u}}
    {f : C.1 ⟶ D.1} {g : C'.1 ⟶ D'.1}
    (h : ((catInfinity.edgeEquiv C D).symm f).val = ((catInfinity.edgeEquiv C' D').symm g).val) :
    C = C' ∧ D = D' := by
  let e := (catInfinity.edgeEquiv C D).symm f
  let e' := (catInfinity.edgeEquiv C' D').symm g
  exact ⟨e.property.1.symm.trans (h ▸ e'.property.1),
    e.property.2.symm.trans (h ▸ e'.property.2)⟩

private theorem eq_gridFunctors {C D : SmallQuasicategory.{u}}
    {f g : C.1 ⟶ D.1}
    (h : ((catInfinity.edgeEquiv C D).symm f).val = ((catInfinity.edgeEquiv C D).symm g).val) :
    f = g :=
  (catInfinity.edgeEquiv C D).symm.injective (Subtype.ext h)

private theorem represents_adjointable_congr (left : Bool)
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}}
    {C D C' D' A B A' B' : SmallQuasicategory.{u}}
    {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1} {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1}
    {F : A.1 ⟶ B.1} {J : A.1 ⟶ A'.1} {K : B.1 ⟶ B'.1} {F' : A'.1 ⟶ B'.1}
    {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')}
    {β : functorHomotopyObj (F ≫ K) ≅ functorHomotopyObj (J ≫ F')}
    (hα : Represents s α) (hβ : Represents s β) :
    (if left then LeftAdjointable α else RightAdjointable α) ↔
      (if left then LeftAdjointable β else RightAdjointable β) := by
  obtain ⟨d, h₁, h₂, h₁t, h₂t, hα⟩ := hα
  obtain ⟨e, k₁, k₂, k₁t, k₂t, hβ⟩ := hβ
  have h₁t' := h₁t
  obtain ⟨hG, hV, hd, _⟩ := h₁t'
  have h₂t' := h₂t
  obtain ⟨hU, hG', _, _⟩ := h₂t'
  have k₁t' := k₁t
  obtain ⟨hF, hK, he, _⟩ := k₁t'
  have k₂t' := k₂t
  obtain ⟨hJ, hF', _, _⟩ := k₂t'
  obtain ⟨hC, hD⟩ := eq_gridEndpoints (hG.symm.trans hF)
  obtain ⟨hC', hD'⟩ := eq_gridEndpoints (hG'.symm.trans hF')
  subst A B A' B'
  have ef := eq_gridFunctors (hG.symm.trans hF)
  have eg := eq_gridFunctors (hG'.symm.trans hF')
  have eu := eq_gridFunctors (hU.symm.trans hJ)
  have ev := eq_gridFunctors (hV.symm.trans hK)
  have ed := eq_gridFunctors (hd.symm.trans he)
  subst F F' J K e
  rw [← triangle_class_unique h₁t k₁t, ← triangle_class_unique h₂t k₂t] at hβ
  obtain ⟨z, hz, hi⟩ := triangle_exists_homotopy
    (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ s) G V d
    (by simpa only [Category.assoc, ← boundary.ι_ι] using hG)
    (by simpa only [Category.assoc, ← boundary.ι_ι] using hV)
    (by simpa only [Category.assoc, ← boundary.ι_ι] using hd)
  have hIso : IsIso (natTransHom h₁) := by
    rw [triangle_class_unique h₁t hz]
    exact hi
  have hab : α = β := by
    apply Iso.ext
    exact (cancel_epi (natTransHom h₁)).1 (hα.trans hβ.symm)
  rw [hab]

private theorem mateEquiv_conj_vertical
    {A B C D : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} D]
    {G : A ⥤ B} {G' : C ⥤ D} {R : B ⥤ A} {R' : D ⥤ C}
    {U₀ U₁ : A ⥤ C} {V₀ V₁ : B ⥤ D}
    (adj : G ⊣ R) (adj' : G' ⊣ R') (a : U₀ ⟶ U₁) (b : V₁ ⟶ V₀)
    (φ : U₁ ⋙ G' ⟶ G ⋙ V₁) :
    (show R ⋙ U₀ ⟶ V₀ ⋙ R' from
      mateEquiv adj adj' (Functor.whiskerRight a G' ≫ φ ≫ Functor.whiskerLeft G b)) =
        Functor.whiskerLeft R a ≫ (show R ⋙ U₁ ⟶ V₁ ⋙ R' from mateEquiv adj adj' φ) ≫
          Functor.whiskerRight b R' := by
  ext x
  simp only [mateEquiv_apply, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Functor.comp_obj,
    Functor.comp_map, Functor.map_comp, Category.id_comp, Category.assoc]
  have ha : a.app (R.obj x) ≫ adj'.unit.app (U₁.obj (R.obj x)) =
      adj'.unit.app (U₀.obj (R.obj x)) ≫ R'.map (G'.map (a.app (R.obj x))) :=
    adj'.unit.naturality _
  rw [← reassoc_of% ha]
  have hn : b.app (G.obj (R.obj x)) ≫ V₀.map (adj.counit.app x) =
      V₁.map (adj.counit.app x) ≫ b.app x := (b.naturality (adj.counit.app x)).symm
  have hm := congrArg R'.map hn
  rw [Functor.map_comp, Functor.map_comp] at hm
  erw [Category.comp_id (R'.map (V₀.map (adj.counit.app x))),
    Category.id_comp (R'.map (b.app x))]
  exact congrArg (fun k ↦ a.app (R.obj x) ≫ adj'.unit.app (U₁.obj (R.obj x)) ≫
    R'.map (φ.app (R.obj x)) ≫ k) hm

/-- Conjugates by the two comparison isomorphisms on the vertical edges of a pasted square. -/
private theorem adjointable_conj_paste (left : Bool)
    {C D C' D' C'' D'' : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    [C'.Quasicategory] [D'.Quasicategory] [C''.Quasicategory] [D''.Quasicategory]
    {G : C ⟶ D} {G' : C' ⟶ D'} {G'' : C'' ⟶ D''}
    {U : C ⟶ C'} {V : D ⟶ D'} {U' : C' ⟶ C''} {V' : D' ⟶ D''}
    {U'' : C ⟶ C''} {V'' : D ⟶ D''}
    {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')}
    {β : functorHomotopyObj (G' ≫ V') ≅ functorHomotopyObj (U' ≫ G'')}
    {γ : functorHomotopyObj (G ≫ V'') ≅ functorHomotopyObj (U'' ≫ G'')}
    (a : mapHomotopyCategory U'' ≅ mapHomotopyCategory (U ≫ U'))
    (b : mapHomotopyCategory V'' ≅ mapHomotopyCategory (V ≫ V'))
    (hc : homotopySquareIso γ = Functor.isoWhiskerLeft (mapHomotopyCategory G) b ≪≫
      homotopySquareIso (pasteSquare α β) ≪≫
      Functor.isoWhiskerRight a.symm (mapHomotopyCategory G''))
    (hp : if left then LeftAdjointable (pasteSquare α β) else RightAdjointable (pasteSquare α β)) :
    if left then LeftAdjointable γ else RightAdjointable γ := by
  cases left
  · change RightAdjointable (pasteSquare α β) at hp
    change RightAdjointable γ
    obtain ⟨hG, hG'', R, R', adj, adj', hm⟩ :=
      rightAdjointable_iff.1 hp
    refine rightAdjointable_iff.2 ⟨hG, hG'', R, R', adj, adj', ?_⟩
    rw [hc]
    simp only [Iso.trans_inv, Functor.isoWhiskerRight_inv, Iso.symm_inv,
      Functor.isoWhiskerLeft_inv, Category.assoc]
    have hmate := mateEquiv_conj_vertical adj adj' a.hom b.inv
      (homotopySquareIso (pasteSquare α β)).inv
    have hconj : IsIso (Functor.whiskerLeft R a.hom ≫
        (show R ⋙ mapHomotopyCategory (U ≫ U') ⟶ mapHomotopyCategory (V ≫ V') ⋙ R' from
          mateEquiv adj adj' (homotopySquareIso (pasteSquare α β)).inv) ≫
        Functor.whiskerRight b.inv R') := by infer_instance
    exact (congrArg (fun f : R ⋙ mapHomotopyCategory U'' ⟶ mapHomotopyCategory V'' ⋙ R' ↦
      IsIso f) hmate).mpr hconj
  · change LeftAdjointable (pasteSquare α β) at hp
    change LeftAdjointable γ
    obtain ⟨hG, hG'', hm⟩ := leftAdjointable_iff.1 hp
    refine leftAdjointable_iff.2 ⟨hG, hG'', ?_⟩
    rw [hc]
    exact isLeftAdjointable_conj _ b a hm

/-- The square comparisons and vertical-face isomorphisms for the three faces of a prism. -/
private def PrismComparison
    (p : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u}) : Prop :=
  ∃ (C D C' D' C'' D'' : SmallQuasicategory.{u})
      (G : C.1 ⟶ D.1) (G' : C'.1 ⟶ D'.1) (G'' : C''.1 ⟶ D''.1)
      (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1) (U' : C'.1 ⟶ C''.1) (V' : D'.1 ⟶ D''.1)
      (U'' : C.1 ⟶ C''.1) (V'' : D.1 ⟶ D''.1)
      (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G'))
      (β : functorHomotopyObj (G' ≫ V') ≅ functorHomotopyObj (U' ≫ G''))
      (γ : functorHomotopyObj (G ≫ V'') ≅ functorHomotopyObj (U'' ≫ G''))
      (a : mapHomotopyCategory U'' ≅ mapHomotopyCategory (U ≫ U'))
      (b : mapHomotopyCategory V'' ≅ mapHomotopyCategory (V ≫ V')),
    Represents (Δ[1] ◁ stdSimplex.δ 2 ≫ p) α ∧ Represents (Δ[1] ◁ stdSimplex.δ 0 ≫ p) β ∧
      Represents (Δ[1] ◁ stdSimplex.δ 1 ≫ p) γ ∧
      homotopySquareIso γ = Functor.isoWhiskerLeft (mapHomotopyCategory G) b ≪≫
        homotopySquareIso (pasteSquare α β) ≪≫
        Functor.isoWhiskerRight a.symm (mapHomotopyCategory G'')

private theorem adjointableSquare_iff {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}}
    (left : Bool) {C D C' D' : SmallQuasicategory.{u}}
    {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1} {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1}
    {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')} (hα : Represents s α) :
    AdjointableSquare left s ↔ (if left then LeftAdjointable α else RightAdjointable α) := by
  constructor
  · rintro ⟨A, B, A', B', F, J, K, F', β, hβ, hb⟩
    exact (represents_adjointable_congr left hβ hα).1 hb
  · exact fun ha ↦ ⟨C, D, C', D', G, U, V, G', α, hα, ha⟩

/-- The vertical triangle of a prism at the specified horizontal vertex. -/
private theorem prism_vertical_triangle
    (p : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u}) (i : Fin 2) :
    let f := gridFunctor p (le_refl i) (by decide : (0 : Fin 3) ≤ 1)
    let g := gridFunctor p (le_refl i) (by decide : (1 : Fin 3) ≤ 2)
    let k := gridFunctor p (le_refl i) (by decide : (0 : Fin 3) ≤ 2)
    let τ := lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[2] : SSet.{u + 1})) ≫ p
    ∃ h : SSet.Homotopy k (f ≫ g), Triangle τ f g k h ∧ IsIso (natTransHom h) := by
  dsimp only
  apply triangle_exists_homotopy <;>
    rw [gridFunctor_edge, ← Category.assoc] <;>
    apply congrArg (· ≫ p) <;>
    apply CartesianMonoidalCategory.hom_ext <;>
    (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)

/-- Read the square of a prism between two time vertices on their actual common corners. -/
private theorem prism_square_exists_comparison
    (p : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u})
    {i j : Fin 3} (hij : i ≤ j) :
    let G := gridFunctor p (by decide : (0 : Fin 2) ≤ 1) (le_refl i)
    let U := gridFunctor p (le_refl 0) hij
    let V := gridFunctor p (le_refl 1) hij
    let G' := gridFunctor p (by decide : (0 : Fin 2) ≤ 1) (le_refl j)
    ∃ α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G'),
      Represents (Δ[1] ◁ stdSimplex.map (SimplexCategory.mkOfLe i j hij) ≫ p) α := by
  intro G U V G'
  let k := gridFunctor p (by decide : (0 : Fin 2) ≤ 1) hij
  let incline := (Δ[1] : SSet.{u + 1}) ◁ stdSimplex.map (SimplexCategory.mkOfLe i j hij)
  let τ₁ := lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ incline ≫ p
  let τ₂ := lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ incline ≫ p
  have h₁ : ∃ f₁ : SSet.Homotopy k (G ≫ V), Triangle τ₁ G V k f₁ ∧ IsIso (natTransHom f₁) := by
    apply triangle_exists_homotopy <;>
      simp only [G, V, k, gridFunctor_edge, τ₁, ← Category.assoc] <;>
      apply congrArg (· ≫ p) <;>
      apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro l; fin_cases l <;> rfl)
  have h₂ : ∃ f₂ : SSet.Homotopy k (U ≫ G'), Triangle τ₂ U G' k f₂ ∧ IsIso (natTransHom f₂) := by
    apply triangle_exists_homotopy <;>
      simp only [U, G', k, gridFunctor_edge, τ₂, ← Category.assoc] <;>
      apply congrArg (· ≫ p) <;>
      apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro l; fin_cases l <;> rfl)
  obtain ⟨f₁, ht₁, hi₁⟩ := h₁
  obtain ⟨f₂, ht₂, hi₂⟩ := h₂
  let a := asIso (natTransHom f₁)
  let b := asIso (natTransHom f₂)
  refine ⟨a.symm ≪≫ b, k, f₁, f₂, ht₁, ht₂, ?_⟩
  change a.hom ≫ a.inv ≫ b.hom = b.hom
  exact a.hom_inv_id_assoc _

/-- The coherence equation for the actual three squares and two vertical triangles of a prism. -/
private def PrismEquation (p : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u}) : Prop :=
  let h : (0 : Fin 2) ≤ 1 := by decide
  let h₀₁ : (0 : Fin 3) ≤ 1 := by decide
  let h₁₂ : (1 : Fin 3) ≤ 2 := by decide
  let h₀₂ : (0 : Fin 3) ≤ 2 := by decide
  let G₀ := gridFunctor p h (le_refl 0)
  let G₁ := gridFunctor p h (le_refl 1)
  let G₂ := gridFunctor p h (le_refl 2)
  let U₀₁ := gridFunctor p (le_refl 0) h₀₁
  let V₀₁ := gridFunctor p (le_refl 1) h₀₁
  let U₁₂ := gridFunctor p (le_refl 0) h₁₂
  let V₁₂ := gridFunctor p (le_refl 1) h₁₂
  let U₀₂ := gridFunctor p (le_refl 0) h₀₂
  let V₀₂ := gridFunctor p (le_refl 1) h₀₂
  ∀ (α : functorHomotopyObj (G₀ ≫ V₀₁) ≅ functorHomotopyObj (U₀₁ ≫ G₁))
    (β : functorHomotopyObj (G₁ ≫ V₁₂) ≅ functorHomotopyObj (U₁₂ ≫ G₂))
    (γ : functorHomotopyObj (G₀ ≫ V₀₂) ≅ functorHomotopyObj (U₀₂ ≫ G₂))
    (a : functorHomotopyObj U₀₂ ≅ functorHomotopyObj (U₀₁ ≫ U₁₂))
    (b : functorHomotopyObj V₀₂ ≅ functorHomotopyObj (V₀₁ ≫ V₁₂)),
    Represents (Δ[1] ◁ stdSimplex.δ 2 ≫ p) α →
    Represents (Δ[1] ◁ stdSimplex.δ 0 ≫ p) β →
    Represents (Δ[1] ◁ stdSimplex.δ 1 ≫ p) γ →
    (∃ t, Triangle (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ p) U₀₁ U₁₂ U₀₂ t ∧
      natTransHom t = a.hom) →
    (∃ t, Triangle (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ p) V₀₁ V₁₂ V₀₂ t ∧
      natTransHom t = b.hom) →
    homotopySquareIso γ = Functor.isoWhiskerLeft (mapHomotopyCategory G₀) (homotopyNatIso b) ≪≫
      homotopySquareIso (pasteSquare α β) ≪≫
      Functor.isoWhiskerRight (homotopyNatIso a).symm (mapHomotopyCategory G₂)

set_option maxHeartbeats 650000 in
private theorem prismComparison_of_equation
    (p : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u}) (hc : PrismEquation p) :
    PrismComparison p := by
  obtain ⟨α, hα⟩ := prism_square_exists_comparison p (by decide : (0 : Fin 3) ≤ 1)
  obtain ⟨β, hβ⟩ := prism_square_exists_comparison p (by decide : (1 : Fin 3) ≤ 2)
  obtain ⟨γ, hγ⟩ := prism_square_exists_comparison p (by decide : (0 : Fin 3) ≤ 2)
  have d₂ : (stdSimplex.map (SimplexCategory.mkOfLe 0 1 (by decide)) :
      (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) = stdSimplex.δ 2 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  have d₀ : (stdSimplex.map (SimplexCategory.mkOfLe 1 2 (by decide)) :
      (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) = stdSimplex.δ 0 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  have d₁ : (stdSimplex.map (SimplexCategory.mkOfLe 0 2 (by decide)) :
      (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) = stdSimplex.δ 1 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [d₂] at hα
  rw [d₀] at hβ
  rw [d₁] at hγ
  obtain ⟨a, ha, hnₐ⟩ := prism_vertical_triangle p 0
  obtain ⟨b, hb, hnᵦ⟩ := prism_vertical_triangle p 1
  let a' := asIso (natTransHom a)
  let b' := asIso (natTransHom b)
  have h := hc α β γ a' b' hα hβ hγ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  exact ⟨gridObj p 0 0, gridObj p 1 0, gridObj p 0 1, gridObj p 1 1, gridObj p 0 2, gridObj p 1 2,
    gridFunctor p (by decide : (0 : Fin 2) ≤ 1) (le_refl 0),
    gridFunctor p (by decide : (0 : Fin 2) ≤ 1) (le_refl 1),
    gridFunctor p (by decide : (0 : Fin 2) ≤ 1) (le_refl 2),
    gridFunctor p (le_refl 0) (by decide : (0 : Fin 3) ≤ 1),
    gridFunctor p (le_refl 1) (by decide : (0 : Fin 3) ≤ 1),
    gridFunctor p (le_refl 0) (by decide : (1 : Fin 3) ≤ 2),
    gridFunctor p (le_refl 1) (by decide : (1 : Fin 3) ≤ 2),
    gridFunctor p (le_refl 0) (by decide : (0 : Fin 3) ≤ 2),
    gridFunctor p (le_refl 1) (by decide : (0 : Fin 3) ≤ 2),
    α, β, γ, homotopyNatIso a', homotopyNatIso b', hα, hβ, hγ, h⟩

/-- Read the path of a tetrahedral face directly in the small functor space. -/
private theorem triangle_face_readback
    {B : (∂Δ[3] : SSet.{u + 1}) ⟶ catInfinity.{u}} (i : Fin 4)
    {A C D : SmallQuasicategory.{u}} {f : A.1 ⟶ C.1} {g : C.1 ⟶ D.1}
    {k : A.1 ⟶ D.1} {h : SSet.Homotopy k (f ≫ g)}
    (ht : Triangle (boundary.ι i ≫ B) f g k h)
    (e : (tetraVertex B (i.succAbove 0) ⟶[SSet.{u + 1}] tetraVertex B (i.succAbove 2)) =
      (A ⟶[SSet.{u + 1}] D)) :
    let E := (catInfinity.homIsoULiftEquivalenceCore A D).hom ≫
      SSet.uliftFunctor.map (equivalenceCore ((ihom A.1).obj D.1)).ι
    (SSet.yonedaEquiv ((trianglePath ≫ tetraFaceMap B i 0 2) ≫ eqToHom e ≫ E)).down =
      (natTransEdge h).edge := by
  intro E
  obtain ⟨hf, hg, hk, ht⟩ := ht
  let τ := boundary.ι i ≫ B
  let b := (boundary 2).ι ≫ τ
  let t : CoherentNerveBoundaryFillers.NerveFillers b := ⟨τ, rfl⟩
  obtain ⟨q, hq⟩ := coherentNerveTriangleEdge_path b t
  let r := congrArg₂ (fun x y : catInfinitySimplicial.{u} ↦ x ⟶[SSet.{u + 1}] y)
    (tetraFaceObjEq B i 0) (tetraFaceObjEq B i 2)
  let s := q.symm.trans (r.trans e)
  have hw := catInfinity.twoSimplexEquiv_apply_edge b hf hg hk t s
  have he : (coherentNerveTriangleEdge b t).edge =
      SSet.yonedaEquiv (simplicialIntervalCubeIso.hom ≫
        (CoherentNerveBoundaryFillers.fillerEquiv b t).val) := rfl
  rw [← he] at hw
  have hp : (trianglePath ≫ tetraFaceMap B i 0 2) ≫ eqToHom e =
      SSet.yonedaEquiv.symm (catInfinity.twoSimplexEquiv b hf hg hk t).edge := by
    have hh : (trianglePath ≫ tetraFaceMap B i 0 2) ≫ eqToHom e =
        SSet.yonedaEquiv.symm (coherentNerveTriangleEdge b t).edge ≫ eqToHom s := by
      rw [hq]
      unfold tetraFaceMap coherentNerveTrianglePath
      have transport {W X Y Z T U : SSet.{u + 1}} (a : W ⟶ X) (m : X ⟶ Y)
          (r : Y = Z) (e : Z = U) (q : Y = T) (s : T = U) :
          (a ≫ m ≫ eqToHom r) ≫ eqToHom e = ((a ≫ m) ≫ eqToHom q) ≫ eqToHom s := by
        simp only [Category.assoc, eqToHom_trans]
      exact transport trianglePath ((SSet.yonedaEquiv τ).map (node 0) (node 2)) r e q s
    rw [hh]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hw.symm
  rw [← Category.assoc, hp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let L := simplicialULiftExpComparison.{u, u + 1} A.1 D.1
  have hE : E ≫ L = catInfinity.homInclusion A D := by
    rw [Category.assoc]
    exact catInfinity.homIsoULiftEquivalenceCore_hom_comp A D
  let _ : IsIso L := isIso_simplicialULiftExpComparison _ _
  have hinj : Function.Injective (L.app (op ⦋1⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  apply congrArg ULift.down (hinj _)
  rw [← NatTrans.comp_app_apply, hE]
  exact ht

open SSet.HomotopyCategory (homMk) in
private theorem homMk_square_transport {X : SSet.{u}} {a b c d a' b' c' d' : X _⦋0⦌}
    (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d)
    (f' : Edge a' b') (g' : Edge b' d') (h' : Edge a' c') (k' : Edge c' d')
    (q : homMk f ≫ homMk g = homMk h ≫ homMk k)
    (hf : f.edge = f'.edge) (hg : g.edge = g'.edge)
    (hh : h.edge = h'.edge) (hk : k.edge = k'.edge) :
    homMk f' ≫ homMk g' = homMk h' ≫ homMk k' := by
  have ea := f.src_eq.symm.trans ((congrArg (X.δ 1) hf).trans f'.src_eq)
  have eb := f.tgt_eq.symm.trans ((congrArg (X.δ 0) hf).trans f'.tgt_eq)
  have ec := h.tgt_eq.symm.trans ((congrArg (X.δ 0) hh).trans h'.tgt_eq)
  have ed := g.tgt_eq.symm.trans ((congrArg (X.δ 0) hg).trans g'.tgt_eq)
  subst a' b' c' d'
  rwa [← Edge.ext hf, ← Edge.ext hg, ← Edge.ext hh, ← Edge.ext hk]

open SSet.HomotopyCategory (homMk) in
private theorem down_square {M : SSet.{u + 1}} [M.KanComplex] {X : SSet.{u}}
    (c : M ⟶ SSet.uliftFunctor.{u+1,u}.obj X)
    {a b d e : M _⦋0⦌} (f : Edge a b) (g : Edge b e) (h : Edge a d) (k : Edge d e)
    (q : FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
      FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k) :
    homMk (edgeULiftDown (f.map c)) ≫ homMk (edgeULiftDown (g.map c)) =
      homMk (edgeULiftDown (h.map c)) ≫ homMk (edgeULiftDown (k.map c)) := by
  have r := congrArg (fromFundamentalGroupoid M).map q
  simp only [Functor.map_comp, fromFundamentalGroupoid_map_homMk] at r
  have s := congrArg (mapHomotopyCategory c).map r
  erw [Functor.map_comp, Functor.map_comp, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at s
  have t := congrArg (homotopyCategoryULiftDown X).map s
  erw [Functor.map_comp, Functor.map_comp, homotopyCategoryULiftDown_map,
    homotopyCategoryULiftDown_map, homotopyCategoryULiftDown_map, homotopyCategoryULiftDown_map] at t
  exact t

open SSet.HomotopyCategory (homMk) in
private theorem prism_side_classes
    (p : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u}) (i : Fin 3)
    {X : SSet.{u}} {a b d e : X _⦋0⦌}
    (f : Edge a b) (g : Edge b e) (h : Edge a d) (k : Edge d e) :
    let B := (boundary 3).ι ≫ prismSimplex i ≫ (β_ (Δ[2] : SSet.{u + 1}) Δ[1]).hom ≫ p
    ∀ c : CoherentNerveBoundaryFillers.endpointHom B ⟶ SSet.uliftFunctor.{u+1,u}.obj X,
    (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 1 0 ≫ c)).down = f.edge →
    (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 0 1 ≫ c)).down = g.edge →
    (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 0 0 ≫ c)).down = h.edge →
    (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 1 1 ≫ c)).down = k.edge →
    homMk f ≫ homMk g = homMk h ≫ homMk k := by
  intro B c hf hg hh hk
  let : (CoherentNerveBoundaryFillers.endpointHom B).KanComplex :=
    catInfinity.kanComplex_hom _ _
  have hc : CoherentNerveTetrahedronCommutes B :=
    coherentNerveTrianglePrism_tetrahedron_commutes
      ((β_ (Δ[2] : SSet.{u + 1}) Δ[1]).hom ≫ p) i catInfinity.kanComplex_hom
  unfold CoherentNerveTetrahedronCommutes at hc
  dsimp only at hc
  have t := down_square c _ _ _ _ hc
  apply homMk_square_transport _ _ _ _ f g h k t
  all_goals rw [SSet.yonedaEquiv_comp] at hf hg hh hk
  · exact hf
  · exact hg
  · exact hh
  · exact hk

private theorem prism_short_edge
    {B : (∂Δ[3] : SSet.{u + 1}) ⟶ catInfinity.{u}} (i : Fin 4) (j : Fin 3)
    {A D : SmallQuasicategory.{u}} (f : A.1 ⟶ D.1)
    (hx : tetraVertex B (i.succAbove (j.succAbove 0)) = A)
    (hy : tetraVertex B (i.succAbove (j.succAbove 1)) = D)
    (hf : stdSimplex.δ j ≫ boundary.ι i ≫ B = ((catInfinity.edgeEquiv A D).symm f).val) :
    (edgePath (j.succAbove 0) (j.succAbove 1) (j.succAboveOrderEmb.monotone (by decide)) ≫
        tetraFaceMap B i (j.succAbove 0) (j.succAbove 1)) ≫
        eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u} ↦ v ⟶[SSet.{u+1}] w) hx hy) =
      SSet.yonedaEquiv.symm (Edge.id ((catInfinity.homVertexEquiv A D).symm f)).edge := by
  let e := (catInfinity.edgeEquiv A D).symm f
  have h := tetraFaceEdge_const_at B i j hx hy (SSet.yonedaEquiv e.val)
    (congrArg SSet.yonedaEquiv hf)
    ((coherentNerveEdge_source e.val).symm.trans e.property.1)
    ((coherentNerveEdge_target e.val).symm.trans e.property.2)
  have he : coherentNerveEdgeEquiv _ _ e = (catInfinity.homVertexEquiv A D).symm f :=
    (coherentNerveEdgeEquiv _ _).apply_symm_apply _
  exact h.trans (congrArg (fun v : (A ⟶[SSet.{u+1}] D) _⦋0⦌ ↦
    SSet.yonedaEquiv.symm (Edge.id v).edge) ((catInfinity.morphismPoint_eq_edgeEquiv e
      ((coherentNerveEdge_source e.val).symm.trans e.property.1)
      ((coherentNerveEdge_target e.val).symm.trans e.property.2)).trans he))

/-- The two unwhiskered sides are the literal face transformations. -/
private theorem prism_triangle_classes
    (p : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u}) (i : Fin 3)
    {A C D Z : SmallQuasicategory.{u}}
    {f : A.1 ⟶ C.1} {g : C.1 ⟶ Z.1} {j : A.1 ⟶ D.1} {l : D.1 ⟶ Z.1}
    {k m : A.1 ⟶ Z.1} (a : SSet.Homotopy k (f ≫ g)) (b : SSet.Homotopy k (j ≫ l))
    (r : SSet.Homotopy (f ≫ g) m) (s : SSet.Homotopy (j ≫ l) m) :
    let B := (boundary 3).ι ≫ prismSimplex i ≫ (β_ (Δ[2] : SSet.{u + 1}) Δ[1]).hom ≫ p
    ∀ e : CoherentNerveBoundaryFillers.endpointHom B = (A ⟶[SSet.{u + 1}] Z),
    let c := eqToHom e ≫ (catInfinity.homIsoULiftEquivalenceCore A Z).hom ≫
      SSet.uliftFunctor.map (equivalenceCore ((ihom A.1).obj Z.1)).ι
    Triangle (boundary.ι 2 ≫ B) f g k a →
    Triangle (boundary.ι 1 ≫ B) j l k b →
    (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 0 1 ≫ c)).down = (natTransEdge r).edge →
    (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 1 1 ≫ c)).down = (natTransEdge s).edge →
    natTransHom a ≫ natTransHom r = natTransHom b ≫ natTransHom s := by
  intro B e c ha hb hr hs
  exact prism_side_classes p i (natTransEdge a) (natTransEdge r) (natTransEdge b)
    (natTransEdge s) c (triangle_face_readback 2 ha e) hr (triangle_face_readback 1 hb e) hs

private noncomputable def smallRead (A D : SmallQuasicategory.{u}) :
    (A ⟶[SSet.{u+1}] D) ⟶ SSet.uliftFunctor.{u+1,u}.obj ((ihom A.1).obj D.1) :=
  (catInfinity.homIsoULiftEquivalenceCore A D).hom ≫
      SSet.uliftFunctor.map (equivalenceCore ((ihom A.1).obj D.1)).ι

private theorem read_comp (A C D : SmallQuasicategory.{u}) :
    eComp SSet.{u+1} A C D ≫ smallRead A D =
      (smallRead A C ⊗ₘ smallRead C D) ≫
      Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u+1,u}) _ _ ≫
      SSet.uliftFunctor.map (MonoidalClosed.comp A.1 C.1 D.1) := by
  have ht (X Y : SmallQuasicategory.{u}) :
      smallRead X Y ≫ simplicialULiftExpComparison.{u,u+1} X.1 Y.1 =
        catInfinity.homInclusion X Y := by
    unfold smallRead
    rw [Category.assoc]
    exact catInfinity.homIsoULiftEquivalenceCore_hom_comp X Y
  let L := simplicialULiftExpComparison.{u,u+1} A.1 D.1
  let _ : IsIso L := isIso_simplicialULiftExpComparison _ _
  apply (cancel_mono L).1
  unfold L
  rw [Category.assoc, ht, catInfinity.eComp_homInclusion, Category.assoc, Category.assoc,
    CatInfinityMarkedModel.liftExp_comp, tensorHom_comp_tensorHom_assoc, ht, ht]

private theorem read_comp_path {A C D : SmallQuasicategory.{u}}
    (x : (Δ[1] : SSet.{u+1}) ⟶ (A ⟶[SSet.{u+1}] C))
    (y : (Δ[1] : SSet.{u+1}) ⟶ (C ⟶[SSet.{u+1}] D)) :
    (SSet.yonedaEquiv ((lift x y ≫ eComp SSet.{u+1} A C D) ≫ smallRead A D)).down =
      (MonoidalClosed.comp A.1 C.1 D.1).app (op ⦋1⦌)
        ((SSet.yonedaEquiv (x ≫ smallRead A C)).down,
         (SSet.yonedaEquiv (y ≫ smallRead C D)).down) := by
  rw [Category.assoc, read_comp, ← Category.assoc, CartesianMonoidalCategory.lift_map]
  exact congrArg ULift.down (uliftFunctor_transport_comp_app (MonoidalClosed.comp A.1 C.1 D.1)
    (op ⦋1⦌) (SSet.yonedaEquiv (x ≫ smallRead A C)) (SSet.yonedaEquiv (y ≫ smallRead C D)))

set_option maxHeartbeats 600000 in
private theorem read_id_path {A D : SmallQuasicategory.{u}} (f : A.1 ⟶ D.1) :
    (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (Edge.id ((catInfinity.homVertexEquiv A D).symm f)).edge ≫ smallRead A D)).down =
      ((ihom A.1).obj D.1).σ 0 (functionSpaceVertexEquiv A.1 D.1 f) := by
  let L := simplicialULiftExpComparison.{u,u+1} A.1 D.1
  let _ : IsIso L := isIso_simplicialULiftExpComparison _ _
  have hinj : Function.Injective (L.app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  have hv : (smallRead A D).app (op ⦋0⦌) ((catInfinity.homVertexEquiv A D).symm f) =
      ULift.up (functionSpaceVertexEquiv A.1 D.1 f) := by
    apply hinj
    rw [simplicialULiftExpComparison_vertex, ← NatTrans.comp_app_apply]
    unfold smallRead L
    rw [Category.assoc, catInfinity.homIsoULiftEquivalenceCore_hom_comp,
      catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply]
    rfl
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hn := (smallRead A D).naturality_apply (SimplexCategory.σ 0).op
    ((catInfinity.homVertexEquiv A D).symm f)
  rw [hv] at hn
  exact congrArg ULift.down hn

open HigherToposTheory.ToposShape in
private theorem read_pre_path {A C D : SmallQuasicategory.{u}} (f : A.1 ⟶ C.1)
    (y : (Δ[1] : SSet.{u+1}) ⟶ (C ⟶[SSet.{u+1}] D)) :
    (SSet.yonedaEquiv ((lift (SSet.yonedaEquiv.symm
      (Edge.id ((catInfinity.homVertexEquiv A C).symm f)).edge) y ≫
        eComp SSet.{u+1} A C D) ≫ smallRead A D)).down =
      ((pre f).app D.1).app (op ⦋1⦌) (SSet.yonedaEquiv (y ≫ smallRead C D)).down := by
  rw [read_comp_path, read_id_path, ← enrichedComp_eq]
  exact enrichedComp_app_left f _

open HigherToposTheory.ToposShape in
private theorem read_post_path {A C D : SmallQuasicategory.{u}} (g : C.1 ⟶ D.1)
    (x : (Δ[1] : SSet.{u+1}) ⟶ (A ⟶[SSet.{u+1}] C)) :
    (SSet.yonedaEquiv ((lift x (SSet.yonedaEquiv.symm
      (Edge.id ((catInfinity.homVertexEquiv C D).symm g)).edge) ≫
        eComp SSet.{u+1} A C D) ≫ smallRead A D)).down =
      ((ihom A.1).map g).app (op ⦋1⦌) (SSet.yonedaEquiv (x ≫ smallRead A C)).down := by
  rw [read_comp_path, read_id_path, ← enrichedComp_eq]
  exact enrichedComp_app_right g _

set_option maxHeartbeats 800000 in
private theorem prism_tetrahedron_classes
    (p : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u}) (i : Fin 3)
    {A C D Z : SmallQuasicategory.{u}}
    {f : A.1 ⟶ C.1} {g : C.1 ⟶ Z.1} {j : A.1 ⟶ D.1} {l : D.1 ⟶ Z.1}
    {n : C.1 ⟶ D.1} {k : A.1 ⟶ Z.1}
    (a : SSet.Homotopy k (f ≫ g)) (b : SSet.Homotopy k (j ≫ l))
    (v : SSet.Homotopy g (n ≫ l)) (w : SSet.Homotopy j (f ≫ n)) :
    let B := (boundary 3).ι ≫ prismSimplex i ≫ (β_ (Δ[2] : SSet.{u + 1}) Δ[1]).hom ≫ p
    tetraVertex B 0 = A → tetraVertex B 1 = C → tetraVertex B 2 = D → tetraVertex B 3 = Z →
    Triangle (boundary.ι 2 ≫ B) f g k a →
    Triangle (boundary.ι 1 ≫ B) j l k b →
    Triangle (boundary.ι 0 ≫ B) n l g v →
    Triangle (boundary.ι 3 ≫ B) f n j w →
    natTransHom a ≫ natTransWhiskerLeft f rfl rfl (natTransHom v) =
      natTransHom b ≫ natTransWhiskerRight l rfl (Category.assoc f n l) (natTransHom w) := by
  intro B e₀ e₁ e₂ e₃ ha hb hv hw
  let r := SliceClassification.homotopyPrecomp f v
  let s : SSet.Homotopy (j ≫ l) (f ≫ n ≫ l) :=
    SliceClassification.homotopyPostcomp l w
  rw [natTransWhiskerLeft_natTransHom f rfl rfl v r rfl,
    natTransWhiskerRight_natTransHom l rfl (Category.assoc f n l) w s rfl]
  let M := fun x y : catInfinitySimplicial.{u} ↦ x ⟶[SSet.{u+1}] y
  refine prism_triangle_classes p i a b r s (congrArg₂ M e₀ e₃) ha hb ?_ ?_
  · have hf : stdSimplex.δ 2 ≫ boundary.ι 3 ≫ B = ((catInfinity.edgeEquiv A C).symm f).val := by
      obtain ⟨h, -⟩ := hw
      rwa [boundary.ι_ι_assoc] at h
    have h := prism_short_edge 3 2 f e₀ e₁ hf
    have t := triangle_face_readback 0 hv (congrArg₂ M e₁ e₃)
    change (SSet.yonedaEquiv ((lift (edgePath 0 1 (by decide) ≫ tetraFaceMap B 3 0 1)
      (trianglePath ≫ tetraFaceMap B 0 0 2) ≫ eComp SSet.{u+1} (tetraVertex B 0)
        (tetraVertex B 1) (tetraVertex B 3)) ≫ eqToHom (congrArg₂ M e₀ e₃) ≫ smallRead A Z)).down =
        SSet.yonedaEquiv (curry (f ▷ Δ[1] ≫ v.h))
    erw [← Category.assoc, transport_lift_eComp e₀ e₁ e₃, h, read_pre_path, Category.assoc, t]
    rw [← curry_pre_app, SSet.yonedaEquiv_comp]
    rfl
  · have hl : stdSimplex.δ 0 ≫ boundary.ι 0 ≫ B = ((catInfinity.edgeEquiv D Z).symm l).val := by
      obtain ⟨_, h, -⟩ := hv
      rwa [boundary.ι_ι_assoc] at h
    have h := prism_short_edge 0 0 l e₂ e₃ hl
    have t := triangle_face_readback 3 hw (congrArg₂ M e₀ e₂)
    change (SSet.yonedaEquiv ((lift (trianglePath ≫ tetraFaceMap B 3 0 2)
      (edgePath 1 2 (by decide) ≫ tetraFaceMap B 0 1 2) ≫ eComp SSet.{u+1} (tetraVertex B 0)
        (tetraVertex B 2) (tetraVertex B 3)) ≫ eqToHom (congrArg₂ M e₀ e₃) ≫ smallRead A Z)).down =
        SSet.yonedaEquiv (curry (w.h ≫ l))
    erw [← Category.assoc, transport_lift_eComp e₀ e₂ e₃, h, read_post_path, Category.assoc, t]
    rw [curry_natural_right, SSet.yonedaEquiv_comp]
    rfl

private theorem prism_vertex_pair {B : (∂Δ[3] : SSet.{u+1}) ⟶ catInfinity.{u}}
    (i : Fin 4) (j : Fin 3) {A D : SmallQuasicategory.{u}} {f : A.1 ⟶ D.1}
    (h : boundary.ι j ≫ (boundary 2).ι ≫ boundary.ι i ≫ B =
      ((catInfinity.edgeEquiv A D).symm f).val) :
    tetraVertex B (i.succAbove (j.succAbove 0)) = A ∧
    tetraVertex B (i.succAbove (j.succAbove 1)) = D := by
  rw [boundary.ι_ι_assoc] at h
  let e := (catInfinity.edgeEquiv A D).symm f
  have ht (k : Fin 2) : tetraVertex B (i.succAbove (j.succAbove k)) =
      (SSet.yonedaEquiv e.val).obj (node k) := by
    refine (tetraFaceObjEq B i _).symm.trans ?_
    have q := (SSet.yonedaEquiv_naturality (SimplexCategory.δ j) (boundary.ι i ≫ B)).trans
      (congrArg SSet.yonedaEquiv h)
    exact congrArg (fun E : cosimplicialThickening.{u+1}.obj ⦋1⦌ ⟶ catInfinitySimplicial.{u} ↦
      E.obj (node k)) q
  exact ⟨(ht 0).trans ((coherentNerveEdge_source e.val).symm.trans e.property.1),
    (ht 1).trans ((coherentNerveEdge_target e.val).symm.trans e.property.2)⟩

private noncomputable def prismTri
    (p : (Δ[1] : SSet.{u+1}) ⊗ Δ[2] ⟶ catInfinity.{u}) (i : Fin 3) (j : Fin 4) :
    (Δ[2] : SSet.{u+1}) ⟶ catInfinity.{u} :=
  boundary.ι j ≫ (boundary 3).ι ≫ prismSimplex i ≫ (β_ (Δ[2] : SSet.{u+1}) Δ[1]).hom ≫ p

private theorem prism_faces (p : (Δ[1] : SSet.{u+1}) ⊗ Δ[2] ⟶ catInfinity.{u}) :
    let upper (i : Fin 3) := lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ Δ[1] ◁ stdSimplex.δ i ≫ p
    let lower (i : Fin 3) := lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ Δ[1] ◁ stdSimplex.δ i ≫ p
    let side (i : Fin 2) := lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[2]) ≫ p
    prismTri p 0 0 = side 1 ∧ prismTri p 0 2 = upper 1 ∧ prismTri p 0 3 = upper 2 ∧
    prismTri p 1 0 = upper 0 ∧ prismTri p 1 3 = lower 2 ∧
    prismTri p 2 0 = lower 0 ∧ prismTri p 2 1 = lower 1 ∧ prismTri p 2 3 = side 0 ∧
    prismTri p 0 1 = prismTri p 1 1 ∧ prismTri p 1 2 = prismTri p 2 2 := by
  dsimp only [prismTri]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← Category.assoc] <;>
    apply congrArg (· ≫ p) <;>
    apply CartesianMonoidalCategory.hom_ext <;>
    (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro l; fin_cases l <;> rfl)

private theorem prism_middle_triangles
    (p : (Δ[1] : SSet.{u+1}) ⊗ Δ[2] ⟶ catInfinity.{u})
    {A B C D F : SmallQuasicategory.{u}}
    {G : A.1 ⟶ B.1} {H : C.1 ⟶ D.1}
    {U : A.1 ⟶ C.1} {V : B.1 ⟶ D.1} {V' : D.1 ⟶ F.1} {V'' : B.1 ⟶ F.1}
    {d : A.1 ⟶ D.1} {e : C.1 ⟶ F.1} {k : A.1 ⟶ F.1}
    {x : SSet.Homotopy d (G ≫ V)} {y : SSet.Homotopy d (U ≫ H)}
    {z : SSet.Homotopy e (H ≫ V')} {t : SSet.Homotopy k (G ≫ V'')}
    (hx : Triangle (prismTri p 0 3) G V d x)
    (hy : Triangle (prismTri p 1 3) U H d y)
    (hz : Triangle (prismTri p 1 0) H V' e z)
    (ht : Triangle (prismTri p 0 2) G V'' k t) :
    (∃ m : SSet.Homotopy k (d ≫ V'), Triangle (prismTri p 0 1) d V' k m) ∧
    (∃ n : SSet.Homotopy k (U ≫ e), Triangle (prismTri p 1 2) U e k n) := by
  obtain ⟨_, _, hd, _⟩ := hx
  obtain ⟨hu, _, _, _⟩ := hy
  obtain ⟨_, hv, he, _⟩ := hz
  obtain ⟨_, _, hk, _⟩ := ht
  constructor
  · suffices ∃ m : SSet.Homotopy k (d ≫ V'), Triangle (prismTri p 0 1) d V' k m ∧
        IsIso (natTransHom m) from ⟨this.choose, this.choose_spec.1⟩
    apply triangle_exists_homotopy
    · rw [← hd, boundary.ι_ι_assoc]
      unfold prismTri
      simp only [← Category.assoc]
      apply congrArg (· ≫ p)
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro l; fin_cases l <;> rfl)
    · rw [← hv, boundary.ι_ι_assoc]
      unfold prismTri
      simp only [← Category.assoc]
      apply congrArg (· ≫ p)
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro l; fin_cases l <;> rfl)
    · rw [← hk, boundary.ι_ι_assoc]
      unfold prismTri
      simp only [← Category.assoc]
      apply congrArg (· ≫ p)
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro l; fin_cases l <;> rfl)
  · suffices ∃ n : SSet.Homotopy k (U ≫ e), Triangle (prismTri p 1 2) U e k n ∧
        IsIso (natTransHom n) from ⟨this.choose, this.choose_spec.1⟩
    apply triangle_exists_homotopy
    · rw [← hu, boundary.ι_ι_assoc]
      unfold prismTri
      simp only [← Category.assoc]
      apply congrArg (· ≫ p)
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro l; fin_cases l <;> rfl)
    · rw [← he, boundary.ι_ι_assoc]
      unfold prismTri
      simp only [← Category.assoc]
      apply congrArg (· ≫ p)
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro l; fin_cases l <;> rfl)
    · rw [← hk, boundary.ι_ι_assoc]
      unfold prismTri
      simp only [← Category.assoc]
      apply congrArg (· ≫ p)
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro l; fin_cases l <;> rfl)
set_option maxHeartbeats 500000 in
private theorem prism_face_equation
    (p : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u}) (i : Fin 3)
    {A C D Z : SmallQuasicategory.{u}}
    {f : A.1 ⟶ C.1} {g : C.1 ⟶ Z.1} {j : A.1 ⟶ D.1} {l : D.1 ⟶ Z.1}
    {n : C.1 ⟶ D.1} {k : A.1 ⟶ Z.1}
    (a : SSet.Homotopy k (f ≫ g)) (b : SSet.Homotopy k (j ≫ l))
    (v : SSet.Homotopy g (n ≫ l)) (w : SSet.Homotopy j (f ≫ n)) :
    Triangle (prismTri p i 2) f g k a →
    Triangle (prismTri p i 1) j l k b →
    Triangle (prismTri p i 0) n l g v →
    Triangle (prismTri p i 3) f n j w →
    natTransHom a ≫ natTransWhiskerLeft f rfl rfl (natTransHom v) =
      natTransHom b ≫ natTransWhiskerRight l rfl (Category.assoc f n l) (natTransHom w) := by
  intro ha hb hv hw
  have e := hw
  obtain ⟨hf, _, _, _⟩ := e
  have e' := hv
  obtain ⟨_, hl, _, _⟩ := e'
  unfold prismTri at hf hl
  obtain ⟨e₀, e₁⟩ := prism_vertex_pair 3 2 hf
  obtain ⟨e₂, e₃⟩ := prism_vertex_pair 0 0 hl
  exact prism_tetrahedron_classes p i a b v w e₀ e₁ e₂ e₃ ha hb hv hw

private theorem triangle_iso {A B D : SmallQuasicategory.{u}}
    {t : (Δ[2] : SSet.{u+1}) ⟶ catInfinity.{u}}
    {f : A.1 ⟶ B.1} {g : B.1 ⟶ D.1} {k : A.1 ⟶ D.1}
    {h : SSet.Homotopy k (f ≫ g)} (ht : Triangle t f g k h) : IsIso (natTransHom h) := by
  have ht' := ht
  obtain ⟨hf, hg, hk, -⟩ := ht'
  rw [boundary.ι_ι_assoc] at hf hg hk
  obtain ⟨h', ht', hi⟩ := triangle_exists_homotopy t f g k hf hg hk
  rwa [triangle_class_unique ht ht']

private theorem prism_cancel {X : Type*} [Category* X]
    {K A B C D E F H : X} (x : K ⟶ A) [IsIso x] (y : K ⟶ B)
    (m : K ⟶ C) (n : K ⟶ D) (b : A ⟶ E) (a : B ⟶ H)
    (l : C ⟶ E) (r : C ⟶ F) (s : D ⟶ F) (t : D ⟶ H)
    (α : E ⟶ F) (β : F ⟶ H) (γ : A ⟶ B)
    (h₀ : x ≫ b = m ≫ l) (h₁ : n ≫ s = m ≫ r) (h₂ : n ≫ t = y ≫ a)
    (hα : l ≫ α = r) (hβ : s ≫ β = t) (hγ : x ≫ γ = y) :
    γ ≫ a = b ≫ α ≫ β := by
  rw [← cancel_epi x, ← Category.assoc, hγ, ← h₂, ← hβ, ← Category.assoc,
    h₁, Category.assoc, ← hα, Category.assoc, ← Category.assoc m, ← h₀, Category.assoc]

set_option maxHeartbeats 950000 in
private theorem prism_equation_of_faces
    (p : (Δ[1] : SSet.{u+1}) ⊗ Δ[2] ⟶ catInfinity.{u})
    {A B C D E F : SmallQuasicategory.{u}}
    (G₀ : A.1 ⟶ B.1) (G₁ : C.1 ⟶ D.1) (G₂ : E.1 ⟶ F.1)
    (U : A.1 ⟶ C.1) (V : B.1 ⟶ D.1) (U' : C.1 ⟶ E.1) (V' : D.1 ⟶ F.1)
    (U'' : A.1 ⟶ E.1) (V'' : B.1 ⟶ F.1) :
  ∀ (α : functorHomotopyObj (G₀ ≫ V) ≅ functorHomotopyObj (U ≫ G₁))
    (β : functorHomotopyObj (G₁ ≫ V') ≅ functorHomotopyObj (U' ≫ G₂))
    (γ : functorHomotopyObj (G₀ ≫ V'') ≅ functorHomotopyObj (U'' ≫ G₂))
    (a : functorHomotopyObj U'' ≅ functorHomotopyObj (U ≫ U'))
    (b : functorHomotopyObj V'' ≅ functorHomotopyObj (V ≫ V')),
    Represents (Δ[1] ◁ stdSimplex.δ 2 ≫ p) α →
    Represents (Δ[1] ◁ stdSimplex.δ 0 ≫ p) β →
    Represents (Δ[1] ◁ stdSimplex.δ 1 ≫ p) γ →
    (∃ t, Triangle (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ p) U U' U'' t ∧
      natTransHom t = a.hom) →
    (∃ t, Triangle (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ p) V V' V'' t ∧
      natTransHom t = b.hom) →
    homotopySquareIso γ = Functor.isoWhiskerLeft (mapHomotopyCategory G₀) (homotopyNatIso b) ≪≫
      homotopySquareIso (pasteSquare α β) ≪≫
      Functor.isoWhiskerRight (homotopyNatIso a).symm (mapHomotopyCategory G₂) := by
  intro α β γ a b hα hβ hγ ha hb
  obtain ⟨d,x,y,hx,hy,hα⟩ := hα
  obtain ⟨e,z,w,hz,hw,hβ⟩ := hβ
  obtain ⟨k,t,q,ht,hq,hγ⟩ := hγ
  obtain ⟨v,hv,ha⟩ := ha
  obtain ⟨u,hu,hb⟩ := hb
  obtain ⟨f00,f02,f03,f10,f13,f20,f21,f23,f01,f12⟩ := prism_faces p
  dsimp only at f00 f02 f03 f10 f13 f20 f21 f23
  rw [← f00] at hu
  rw [← f02] at ht
  rw [← f03] at hx
  rw [← f10] at hz
  rw [← f13] at hy
  rw [← f20] at hw
  rw [← f21] at hq
  rw [← f23] at hv
  obtain ⟨⟨m,hm⟩, ⟨n,hn⟩⟩ := prism_middle_triangles p hx hy hz ht
  have h0 := prism_face_equation p 0 t m u x ht hm hu hx
  have h1 := prism_face_equation p 1 n m z y hn (f01 ▸ hm) hz hy
  have h2 := prism_face_equation p 2 n q w v (f12 ▸ hn) hq hw hv
  rw [hb] at h0
  rw [ha] at h2
  let _ := triangle_iso ht
  have H : γ.hom ≫ natTransWhiskerRight G₂ rfl (Category.assoc U U' G₂) a.hom =
      natTransWhiskerLeft G₀ rfl rfl b.hom ≫ (pasteSquare α β).hom := by
    refine prism_cancel (natTransHom t) (natTransHom q) (natTransHom m) (natTransHom n)
      _ _ _ _ _ _ (natTransWhiskerRight V' (Category.assoc G₀ V V') (Category.assoc U G₁ V') α.hom)
      (natTransWhiskerLeft U rfl (Category.assoc U U' G₂).symm β.hom) γ.hom h0 h1 h2 ?_ ?_ hγ
    · rw [← natTransWhiskerRight_comp, hα]
    · rw [← natTransWhiskerLeft_comp, hβ]
  ext X
  induction X using SSet.HomotopyCategory.rec with
  | mk X =>
    have H' := congrArg (fun φ ↦ natTransComponent φ X) H
    simp only [natTransComponent_comp, natTransComponent_whiskerRight,
      natTransComponent_whiskerLeft] at H'
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Iso.symm_hom, homotopySquareIso_hom_app]
    erw [homotopyNatIso_hom, homotopyNatIso_inv, homotopyNatTrans_app, homotopyNatTrans_app]
    have cancel {Y : Type u} [Category.{u} Y] {P Q R S : Y}
        (g : P ⟶ Q) (i : Q ⟶ R) (j : R ⟶ Q) (b : P ⟶ S) (c : S ⟶ R)
        (hg : g ≫ i = b ≫ c) (hi : i ≫ j = 𝟙 Q) : g = b ≫ c ≫ j := by
      rw [← Category.assoc, ← hg, Category.assoc, hi, Category.comp_id]
    have hi : natTransComponent a.hom X ≫ natTransComponent a.inv X = 𝟙 _ := by
      rw [← natTransComponent_comp, a.hom_inv_id, natTransComponent_id]
    have hi' := congrArg (mapHomotopyCategory G₂).map hi
    erw [Functor.map_comp, (mapHomotopyCategory G₂).map_id] at hi'
    exact cancel _ _ _ _ _ H' hi'

private theorem prism_equation (p : (Δ[1] : SSet.{u+1}) ⊗ Δ[2] ⟶ catInfinity.{u}) :
    PrismEquation p := by
  unfold PrismEquation
  intro h h₀₁ h₁₂ h₀₂ G₀ G₁ G₂ U V U' V' U'' V''
  exact prism_equation_of_faces p G₀ G₁ G₂ U V U' V' U'' V''

/-- HA 4.7.4.16. Left- and right-adjointable diagrams form the specified subcategories. -/
public theorem adjointableDiagrams : HASpec.adjointableDiagrams.{u} := by
  apply adjointableDiagrams_of_squareClosure adjointableSquare_identity
  intro left p h₁ h₂
  obtain ⟨C, D, C', D', C'', D'', G, G', G'', U, V, U', V', U'', V'', α, β, γ, a, b,
    hα, hβ, hγ, hc⟩ := prismComparison_of_equation p (prism_equation p)
  have h₀₁ := (adjointableSquare_iff left hα).1 h₁
  have h₁₂ := (adjointableSquare_iff left hβ).1 h₂
  apply (adjointableSquare_iff left hγ).2
  apply adjointable_conj_paste left a b hc
  cases left
  · exact RightAdjointable.pasteSquare h₀₁ h₁₂
  · exact LeftAdjointable.pasteSquare h₀₁ h₁₂

end CatInfinity

end HABook
