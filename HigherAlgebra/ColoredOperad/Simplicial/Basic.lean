module

public import HigherAlgebra.ColoredOperad.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Simplicial colored operads

A simplicial colored operad has simplicial sets of operations in place of sets. The structure
`SimplicialColoredOperad O Mul` describes it degree by degree. The unit of a color is a vertex.
Operations of the same degree can be composed, and the simplicial operators commute with the
composition. In each degree `n` the laws of a colored operad hold, where the unit is the degenerate
simplex on the given vertex.

So the operations of degree `n` form a colored operad `SimplicialColoredOperad.degree n` with the
same colors. All results about colored operads can be used in each degree. The simplicial operators
preserve units, composition and relabelling.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v w

namespace HigherAlgebra

/-- A simplicial colored operad with colors `O` and simplicial sets of operations `Mul`. Operations
are composed in each degree, along a map whose fibers are given up to bijection. -/
structure SimplicialColoredOperad (O : Type u)
    (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v}) where
  /-- The unit of a color. -/
  one : ∀ X : O, (Mul PUnit (fun _ ↦ X) X) _⦋0⦌
  /-- Composition of operations of the same degree, along the map that sends `e ⟨j, a⟩` to `j`. -/
  comp : ∀ {n : SimplexCategoryᵒᵖ} {I J : Type w} [Finite I] [Finite J] {F : J → Type w}
    [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
    (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, (Mul (F j) (W j) (Y j)).obj n) →
      (Mul J Y Z).obj n → (Mul I X Z).obj n
  /-- The simplicial operators commute with the composition. -/
  map_comp : ∀ {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n) {I J : Type w} [Finite I] [Finite J]
    {F : J → Type w} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O}
    {Y : J → O} {Z : O} (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, (Mul (F j) (W j) (Y j)).obj m) (ψ : (Mul J Y Z).obj m),
    (Mul I X Z).map s (comp e h φ ψ) =
      comp e h (fun j ↦ (Mul (F j) (W j) (Y j)).map s (φ j)) ((Mul J Y Z).map s ψ)
  /-- The unit law for a unit on the outside. -/
  comp_one : ∀ (n : SimplexCategoryᵒᵖ) {I : Type w} [Finite I] {X : I → O} {Y : O}
    (φ : (Mul I X Y).obj n), comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl)
      (fun _ ↦ φ) ((Mul PUnit (fun _ ↦ Y) Y).map (n.unop.const ⦋0⦌ 0).op (one Y)) = φ
  /-- The unit law for units on the inside. -/
  one_comp : ∀ (n : SimplexCategoryᵒᵖ) {I : Type w} [Finite I] {X : I → O} {Y : O}
    (φ : (Mul I X Y).obj n), comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl)
      (fun i ↦ (Mul PUnit (fun _ ↦ X i) (X i)).map (n.unop.const ⦋0⦌ 0).op (one (X i))) φ = φ
  /-- Associativity for `I → J → K`. Here `g` and `f` give the two maps and `h` gives their
  composite. The bijection `r k` gives the map between the fibers over `k`. -/
  assoc : ∀ (n : SimplexCategoryᵒᵖ) {I J K : Type w} [Finite I] [Finite J] [Finite K]
    {G : J → Type w} {F H : K → Type w}
    [∀ j, Finite (G j)] [∀ k, Finite (F k)] [∀ k, Finite (H k)]
    (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
    (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k)
    (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
    {W : I → O} {X : J → O} {Y : K → O} {Z : O}
    (φ : ∀ j, (Mul (G j) (fun x ↦ W (g ⟨j, x⟩)) (X j)).obj n)
    (ψ : ∀ k, (Mul (F k) (fun a ↦ X (f ⟨k, a⟩)) (Y k)).obj n) (χ : (Mul K Y Z).obj n),
    comp h (fun _ _ ↦ rfl) (fun k ↦
      comp (r k) (fun a x ↦ congrArg W (hr k a x)) (fun a ↦ φ (f ⟨k, a⟩)) (ψ k)) χ =
    comp g (fun _ _ ↦ rfl) φ (comp f (fun _ _ ↦ rfl) ψ χ)

namespace SimplicialColoredOperad

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v}}

/-- A simplicial colored operad is determined by its units and its composition. -/
@[ext]
theorem ext {S T : SimplicialColoredOperad O Mul} (h₁ : S.one = T.one) (h₂ : @S.comp = @T.comp) :
    S = T := by
  cases S; cases T; cases h₁; cases h₂; rfl

/-- A simplicial colored operad is fibrant if its simplicial sets of operations are Kan
complexes. -/
def IsFibrant (_ : SimplicialColoredOperad O Mul) : Prop :=
  ∀ (I : Type w) [Finite I] (X : I → O) (Y : O), (Mul I X Y).KanComplex

variable (S : SimplicialColoredOperad O Mul)

/-- The colored operad formed by the operations of degree `n`. -/
def degree (n : SimplexCategoryᵒᵖ) : ColoredOperad O (fun I _ X Y ↦ (Mul I X Y).obj n) where
  one X := (Mul PUnit (fun _ ↦ X) X).map (n.unop.const ⦋0⦌ 0).op (S.one X)
  comp := S.comp
  comp_one := S.comp_one n
  one_comp := S.one_comp n
  assoc := S.assoc n

/-- The simplicial operators preserve units. -/
theorem map_degree_one {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n) (X : O) :
    (Mul PUnit (fun _ ↦ X) X).map s ((S.degree m).one X) = (S.degree n).one X :=
  (Functor.map_comp_apply (Mul PUnit (fun _ ↦ X) X) (m.unop.const ⦋0⦌ 0).op s (S.one X)).symm

/-- The simplicial operators commute with relabelling. -/
theorem map_degree_relabel {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n) {I I' : Type w} [Finite I]
    [Finite I'] (σ : I ≃ I') {X : I → O} {X' : I' → O} {Y : O} (h : ∀ i, X i = X' (σ i))
    (φ : (Mul I' X' Y).obj m) : (Mul I X Y).map s ((S.degree m).relabel σ h φ) =
      (S.degree n).relabel σ h ((Mul I' X' Y).map s φ) := by
  refine (S.map_comp s _ _ _ _).trans ?_
  exact congrArg (S.comp _ _ · _) (funext fun i ↦ S.map_degree_one s _)

end SimplicialColoredOperad

end HigherAlgebra
