module

public import HigherAlgebra.FinitePointed.Defs
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

open CategoryTheory HigherAlgebra MonoidalCategory Opposite
open scoped Simplicial

universe u v w

/-- Higher Algebra, Notation 2.1.1.22. A simplicial colored operad has a simplicial category `O⊗` of
operators, defined as in 2.1.1.7.

`IsSimplicialColoredOperad` is the definition of 2.1.1.3, in its degreewise form. An object of `Obj`
is an object `⟨n⟩` of `Fin∗` with a sequence of `n` colors. `Map A B` is the coproduct over all maps
`α` of the products over the ordinary elements `j` of the target. An `n`-simplex is thus a map `α`
with an `n`-simplex of operations for each `j`, whose inputs are the colors at `α⁻¹{j}`. The product
is a point if the target is `⟨0⟩`.

The source calls the composition obvious. Here it is `mul`. The component at `k` of a composite is
the composition of the operad along the map from the fiber of `α ≫ β` over `k` to the fiber of `β`
over `k`. The identity `id` has the units as components, with the input indexed by the fiber of the
identity. The claim is that these data are the data of exactly one simplicial category. A simplicial
category is a category enriched in simplicial sets. -/
@[expose] public def HASpec.simplicialCategoryOfOperators : Prop :=
  let Composition (O : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v}) :
      Type _ :=
    ∀ {n : SimplexCategoryᵒᵖ} {I J : Type w} [Finite I] [Finite J] {F : J → Type w}
      [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
      (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, (Mul (F j) (W j) (Y j)).obj n) →
        (Mul J Y Z).obj n → (Mul I X Z).obj n
  -- The definition of a simplicial colored operad. Operations are composed in each degree.
  let IsSimplicialColoredOperad (O : Type u)
      (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v})
      (one : ∀ X : O, (Mul PUnit (fun _ ↦ X) X) _⦋0⦌) (comp : Composition O Mul) : Prop :=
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
  -- The set `α⁻¹{j}`. It never contains the basepoint.
  let fiber {S T : FinitePointed.{w}} (α : S ⟶ T) (j : ULift.{w} (Fin T.arity)) : Type w :=
    {i : ULift.{w} (Fin S.arity) // α.toFun (some i) = some j}
  -- The fiber of `α ≫ β` over `k` is the union of the fibers of `α` over the fiber of `β`.
  let split {S T U : FinitePointed.{w}} (α : S ⟶ T) (β : T ⟶ U) (k : ULift.{w} (Fin U.arity)) :
      (Σ j : fiber β k, fiber α j.1) ≃ fiber (α ≫ β) k :=
    Equiv.ofBijective (fun p ↦ ⟨p.2.1, (congrArg β.toFun p.2.2).trans p.1.2⟩) (by
      constructor
      · rintro ⟨⟨j, hj⟩, i, hi⟩ ⟨⟨j', hj'⟩, i', hi'⟩ h
        obtain rfl : i = i' := congrArg Subtype.val h
        obtain rfl : j = j' := Option.some.inj (hi.symm.trans hi')
        rfl
      · rintro ⟨i, hi⟩
        change β.toFun (α.toFun (some i)) = some k at hi
        cases hj : α.toFun (some i) with
        | none => rw [hj, β.map_point] at hi; cases hi
        | some j => exact ⟨⟨⟨j, hj ▸ hi⟩, i, hj⟩, rfl⟩)
  ∀ (O : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v}) (one) (comp),
    ∀ H : IsSimplicialColoredOperad O Mul one comp,
    let Obj : Type (max u w) := Σ S : FinitePointed.{w}, ULift.{w} (Fin S.arity) → O
    let Map (A B : Obj) : SSet.{max v w} :=
      { obj n := Σ α : A.1 ⟶ B.1, ∀ j, (Mul (fiber α j) (fun i ↦ A.2 i.1) (B.2 j)).obj n
        map s := ↾fun p ↦ ⟨p.1, fun j ↦ (Mul _ _ _).map s (p.2 j)⟩
        map_id _ := by
          ext p
          exacts [rfl, heq_of_eq (funext fun _ ↦ Functor.map_id_apply _ _ _)]
        map_comp _ _ := by
          ext p
          exacts [rfl, heq_of_eq (funext fun _ ↦ Functor.map_comp_apply _ _ _ _)] }
    let id (A : Obj) : 𝟙_ SSet ⟶ Map A A :=
      (Map A A).unitHomEquiv.symm ⟨𝟙 A.1, fun j ↦ comp ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ ⟨⟨⟩, ⟨⟩⟩,
        fun _ ↦ rfl, fun i ↦ Subtype.ext (Option.some.inj i.2).symm⟩ (fun _ _ ↦ rfl)
        (fun _ : PUnit ↦ one (A.2 j)) (one (A.2 j))⟩
    let mul (A B D : Obj) : Map A B ⊗ Map B D ⟶ Map A D :=
      { app n := ↾fun p ↦ ⟨p.1.1 ≫ p.2.1, fun k ↦
          comp (split p.1.1 p.2.1 k) (fun _ _ ↦ rfl) (fun j ↦ p.1.2 j.1) (p.2.2 k)⟩
        naturality _ _ s := by
          ext p
          exacts [rfl, heq_of_eq (funext fun _ ↦ (H.1 s _ _ _ _).symm)] }
    ∃! C : EnrichedCategory SSet Obj, ∃ id_comp comp_id assoc,
      C = { Hom := Map, id, comp := mul, id_comp, comp_id, assoc }
