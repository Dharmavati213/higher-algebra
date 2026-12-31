module

public import HASpec.Ch04.S07.S04.I016
import HigherAlgebra.Quasicategories.AdjointableSquarePasting

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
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

end HABook
