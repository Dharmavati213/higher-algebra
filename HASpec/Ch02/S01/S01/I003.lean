module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst lift snd)
open scoped Simplicial

universe u v w

/-- Higher Algebra, Variant 2.1.1.3. A simplicial colored operad is a colored operad of 2.1.1.1 with
simplicial sets of operations in place of sets.

`IsSimplicialColoredOperad` is the printed definition. The operations `Mul I X Y` form a simplicial
set. The composition is a simplicial map out of the product of the simplicial sets of operations.
The unit of a color is a vertex. The two unit laws and the associativity law are equations between
simplicial maps, in the form of the diagrams of 2.1.1.1. As there, the fibers `F j` of a map `I → J`
are given by a bijection `e` from their disjoint union to `I`. The equation in `Composition` says
that the colors on a fiber are those of `I`.

The source makes no claim about the definition. The statement is an addition. It compares the
definition with a second form, `IsDegreewise`. There one composes `n`-simplices for each `n`. For
each `n` the `n`-simplices satisfy the laws of 2.1.1.1, where the unit is the degenerate `n`-simplex
on the vertex `one X`. The first clause says that the simplicial operators commute with the
composition. So the second form is a simplicial object in colored operads with constant colors. The
claim is that both forms are the same data for given operations and units. The later items use the
second form. -/
@[expose] public def HASpec.simplicialColoredOperad : Prop :=
  let Composition (O : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v}) :
      Type _ :=
    ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
      (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
      (∀ j a, W j a = X (e ⟨j, a⟩)) →
        ((∏ᶜ fun j ↦ Mul (F j) (W j) (Y j)) ⊗ Mul J Y Z ⟶ Mul I X Z)
  -- The printed definition, with simplicial maps.
  let IsSimplicialColoredOperad (O : Type u)
      (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v})
      (one : ∀ X : O, (Mul PUnit (fun _ ↦ X) X) _⦋0⦌)
      (comp : Composition O Mul) : Prop :=
    (∀ {I : Type w} [Finite I] {X : I → O} {Y : O},
      lift (Pi.lift fun _ ↦ 𝟙 (Mul I X Y)) (SSet.const (one Y)) ≫
        comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) = 𝟙 _) ∧
    (∀ {I : Type w} [Finite I] {X : I → O} {Y : O},
      lift (Pi.lift fun i ↦ SSet.const (one (X i))) (𝟙 (Mul I X Y)) ≫
        comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl) = 𝟙 _) ∧
    ∀ {I J K : Type w} [Finite I] [Finite J] [Finite K] {G : J → Type w} {F H : K → Type w}
      [∀ j, Finite (G j)] [∀ k, Finite (F k)] [∀ k, Finite (H k)]
      (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
      (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k)
      (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
      {W : I → O} {X : J → O} {Y : K → O} {Z : O},
      let P := ∏ᶜ fun j ↦ Mul (G j) (fun x ↦ W (g ⟨j, x⟩)) (X j)
      let Q := ∏ᶜ fun k ↦ Mul (F k) (fun a ↦ X (f ⟨k, a⟩)) (Y k)
      lift (Pi.lift fun k ↦
          lift (Pi.lift fun a ↦ fst P (Q ⊗ Mul K Y Z) ≫ Pi.π _ (f ⟨k, a⟩))
            (snd P (Q ⊗ Mul K Y Z) ≫ fst Q (Mul K Y Z) ≫ Pi.π _ k) ≫
          comp (r k) (fun a x ↦ congrArg W (hr k a x)))
        (snd P (Q ⊗ Mul K Y Z) ≫ snd Q (Mul K Y Z)) ≫ comp h (fun _ _ ↦ rfl) =
      P ◁ comp f (fun _ _ ↦ rfl) ≫ comp g (fun _ _ ↦ rfl)
  let DegreewiseComposition (O : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v}) :
      Type _ :=
    ∀ {n : SimplexCategoryᵒᵖ} {I J : Type w} [Finite I] [Finite J] {F : J → Type w}
      [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
      (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, (Mul (F j) (W j) (Y j)).obj n) →
        (Mul J Y Z).obj n → (Mul I X Z).obj n
  -- The second form: composition of `n`-simplices for each `n`.
  let IsDegreewise (O : Type u)
      (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v})
      (one : ∀ X : O, (Mul PUnit (fun _ ↦ X) X) _⦋0⦌)
      (comp : DegreewiseComposition O Mul) : Prop :=
    let unit (n : SimplexCategoryᵒᵖ) (X : O) : (Mul PUnit (fun _ ↦ X) X).obj n :=
      (Mul PUnit (fun _ ↦ X) X).map (n.unop.const ⦋0⦌ 0).op (one X)
    (∀ {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n) {I J : Type w} [Finite I] [Finite J] {F : J → Type w}
      [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O}
      (h : ∀ j a, W j a = X (e ⟨j, a⟩)) (φ : ∀ j, (Mul (F j) (W j) (Y j)).obj m)
      (ψ : (Mul J Y Z).obj m), (Mul I X Z).map s (comp e h φ ψ) =
        comp e h (fun j ↦ (Mul (F j) (W j) (Y j)).map s (φ j)) ((Mul J Y Z).map s ψ)) ∧
    ∀ n : SimplexCategoryᵒᵖ,
      (∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : (Mul I X Y).obj n),
        comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ φ) (unit n Y) = φ) ∧
      (∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : (Mul I X Y).obj n),
        comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl) (fun i ↦ unit n (X i)) φ = φ) ∧
      ∀ {I J K : Type w} [Finite I] [Finite J] [Finite K] {G : J → Type w} {F H : K → Type w}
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
  ∀ (O : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v})
    (one : ∀ X : O, (Mul PUnit (fun _ ↦ X) X) _⦋0⦌),
    ∃ Φ : {comp : Composition O Mul // IsSimplicialColoredOperad O Mul one comp} ≃
        {comp : DegreewiseComposition O Mul // IsDegreewise O Mul one comp},
      ∀ c {n : SimplexCategoryᵒᵖ} {I J : Type w} [Finite I] [Finite J] {F : J → Type w}
        [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O}
        (h : ∀ j a, W j a = X (e ⟨j, a⟩))
        (s : ((∏ᶜ fun j ↦ Mul (F j) (W j) (Y j)) ⊗ Mul J Y Z).obj n),
        (c.1 e h).app n s =
          (Φ c).1 e h (fun j ↦ (Pi.π (fun j ↦ Mul (F j) (W j) (Y j)) j).app n s.1) s.2
