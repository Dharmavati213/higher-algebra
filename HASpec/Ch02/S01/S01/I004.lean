module

public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

open CategoryTheory

universe u v w

/-- Higher Algebra, Remark 2.1.1.4. The functor from small colored operads to small categories of
2.1.1.2 has a left adjoint. It takes a category to the colored operad with the same objects and only
unary operations. This makes categories a full subcategory of colored operads.

`IsColoredOperad` is the definition of 2.1.1.1. `IsMorphism` says that a map `F` of colors and maps
`Φ` of operations respect units and composition. `IsOperadOf` describes the colored operad of `C`.
There are no operations unless `I` has exactly one element `i`, and then `κ` identifies the maps
`X i ⟶ Y` with the operations. Units are identities and composition is that of `C`.

There are four claims.
* Every category has such a colored operad.
* The adjunction. Restriction to unary operations takes morphisms from it to `O` with map of colors
  `F` to functors from `C` to the underlying category of `O` with object map `F`, and this is a
  bijection. Functors are written out here, as `IsFunctor`. This is a universal arrow for each `C`,
  so it gives the left adjoint and its action on functors.
* Full faithfulness. If `O` also comes from a category, these morphisms are the functors `C ⥤ D`.
* The image. A colored operad is isomorphic to one of these if and only if it has no operations
  with index set `I` unless `I` has exactly one element.

The source writes the index set as `1, …, n`. Here it is any finite set. -/
@[expose] public def HASpec.categoryAsColoredOperad : Prop :=
  -- The definition, with fibers given up to bijection.
  let IsColoredOperad (O : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v)
      (one : ∀ X : O, Mul PUnit (fun _ ↦ X) X)
      (comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
        (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z) :
      Prop :=
    (∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ φ) (one Y) = φ) ∧
    (∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl) (fun i ↦ one (X i)) φ = φ) ∧
    ∀ {I J K : Type w} [Finite I] [Finite J] [Finite K] {G : J → Type w} {F H : K → Type w}
      [∀ j, Finite (G j)] [∀ k, Finite (F k)] [∀ k, Finite (H k)]
      (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
      (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k)
      (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
      {W : I → O} {X : J → O} {Y : K → O} {Z : O} (φ : ∀ j, Mul (G j) (fun x ↦ W (g ⟨j, x⟩)) (X j))
      (ψ : ∀ k, Mul (F k) (fun a ↦ X (f ⟨k, a⟩)) (Y k)) (χ : Mul K Y Z),
      comp h (fun _ _ ↦ rfl) (fun k ↦
        comp (r k) (fun a x ↦ congrArg W (hr k a x)) (fun a ↦ φ (f ⟨k, a⟩)) (ψ k)) χ =
      comp g (fun _ _ ↦ rfl) φ (comp f (fun _ _ ↦ rfl) ψ χ)
  -- `F` and `Φ` form a morphism of colored operads.
  let IsMorphism (O O' : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v)
      (Mul' : ∀ (I : Type w) [Finite I], (I → O') → O' → Type v)
      (one : ∀ X : O, Mul PUnit (fun _ ↦ X) X) (one' : ∀ X : O', Mul' PUnit (fun _ ↦ X) X)
      (comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
        (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z)
      (comp' : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
        (e : (Σ j, F j) ≃ I) {X : I → O'} {W : ∀ j, F j → O'} {Y : J → O'} {Z : O'},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul' (F j) (W j) (Y j)) → Mul' J Y Z → Mul' I X Z)
      (F : O → O') (Φ : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O},
        Mul I X Y → Mul' I (fun i ↦ F (X i)) (F Y)) : Prop :=
    (∀ X, Φ (one X) = one' (F X)) ∧
    ∀ {I J : Type w} [Finite I] [Finite J] {G : J → Type w} [∀ j, Finite (G j)]
      (e : (Σ j, G j) ≃ I) {X : I → O} {W : ∀ j, G j → O} {Y : J → O} {Z : O}
      (h : ∀ j a, W j a = X (e ⟨j, a⟩)) (φ : ∀ j, Mul (G j) (W j) (Y j)) (ψ : Mul J Y Z),
      Φ (comp e h φ ψ) = comp' e (fun j a ↦ congrArg F (h j a)) (fun j ↦ Φ (φ j)) (Φ ψ)
  -- The colored operad of the category `C`. For `I = {i}` its operations are the maps `X i ⟶ Y`.
  let IsOperadOf (C : Type u) [Category.{v} C]
      (Mul : ∀ (I : Type w) [Finite I], (I → C) → C → Type v)
      (one : ∀ X : C, Mul PUnit (fun _ ↦ X) X)
      (comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
        (e : (Σ j, F j) ≃ I) {X : I → C} {W : ∀ j, F j → C} {Y : J → C} {Z : C},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z)
      (κ : ∀ {I : Type w} [Finite I] (i : I), (∀ i', i' = i) → ∀ (X : I → C) (Y : C),
        (X i ⟶ Y) ≃ Mul I X Y) : Prop :=
    IsColoredOperad C Mul one comp ∧
    (∀ (I : Type w) [Finite I] (X : I → C) (Y : C), (¬ ∃ i : I, ∀ i', i' = i) →
      IsEmpty (Mul I X Y)) ∧
    (∀ X, κ PUnit.unit (fun _ ↦ rfl) (fun _ ↦ X) X (𝟙 X) = one X) ∧
    ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
      (e : (Σ j, F j) ≃ I) (j : J) (hj : ∀ j', j' = j) (a : ∀ j, F j) (ha : ∀ j a', a' = a j)
      (hi : ∀ i, i = e ⟨j, a j⟩) (X : I → C) (Y : J → C) (Z : C)
      (f : ∀ j, X (e ⟨j, a j⟩) ⟶ Y j) (g : Y j ⟶ Z),
      comp e (fun _ _ ↦ rfl) (fun j ↦ κ (a j) (ha j) (fun a ↦ X (e ⟨j, a⟩)) (Y j) (f j))
        (κ j hj Y Z g) = κ (e ⟨j, a j⟩) hi X Z (f j ≫ g)
  -- Every category has a colored operad of this kind.
  (∀ (C : Type u) [Category.{v} C], ∃ Mul one comp κ, IsOperadOf C Mul one comp κ) ∧
  -- Morphisms from it to `O` are functors from `C` to the underlying category of `O`.
  (∀ (C : Type u) [Category.{v} C] (Mul) (one) (comp) (κ), IsOperadOf C Mul one comp κ →
    ∀ (O : Type u) (Mul' : ∀ (I : Type w) [Finite I], (I → O) → O → Type v) (one') (comp'),
      IsColoredOperad O Mul' one' comp' → ∀ F : C → O,
      let IsFunctor (G : ∀ {X Y : C}, (X ⟶ Y) → Mul' PUnit (fun _ ↦ F X) (F Y)) : Prop :=
        (∀ X, G (𝟙 X) = one' (F X)) ∧
        ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
          G (f ≫ g) = comp' (Equiv.sigmaPUnit PUnit) (fun _ _ ↦ rfl) (fun _ ↦ G f) (G g)
      (∀ Φ, IsMorphism C O Mul Mul' one one' comp comp' F Φ →
        IsFunctor fun {X Y} f ↦ Φ (κ PUnit.unit (fun _ ↦ rfl) (fun _ ↦ X) Y f)) ∧
      ∀ G, IsFunctor G → ∃! Φ : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
          Mul I X Y → Mul' I (fun i ↦ F (X i)) (F Y),
        IsMorphism C O Mul Mul' one one' comp comp' F Φ ∧
        ∀ {X Y : C} (f : X ⟶ Y), Φ (κ PUnit.unit (fun _ ↦ rfl) (fun _ ↦ X) Y f) = G f) ∧
  -- For two categories, morphisms between their colored operads are functors.
  (∀ (C D : Type u) [Category.{v} C] [Category.{v} D] (Mul) (one) (comp) (κ) (Mul') (one') (comp')
    (κ'), IsOperadOf C Mul one comp κ → IsOperadOf D Mul' one' comp' κ' →
    (∀ G : C ⥤ D, ∃! Φ : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
        Mul I X Y → Mul' I (fun i ↦ G.obj (X i)) (G.obj Y),
      IsMorphism C D Mul Mul' one one' comp comp' G.obj Φ ∧
      ∀ {X Y : C} (f : X ⟶ Y), Φ (κ PUnit.unit (fun _ ↦ rfl) (fun _ ↦ X) Y f) =
        κ' PUnit.unit (fun _ ↦ rfl) (fun _ ↦ G.obj X) (G.obj Y) (G.map f)) ∧
    ∀ F Φ, IsMorphism C D Mul Mul' one one' comp comp' F Φ → ∃ G : C ⥤ D, G.toPrefunctor =
      { obj := F
        map := fun {X Y} f ↦ (κ' PUnit.unit (fun _ ↦ rfl) (fun _ ↦ F X) (F Y)).symm
          (Φ (κ PUnit.unit (fun _ ↦ rfl) (fun _ ↦ X) Y f)) }) ∧
  -- The colored operads of categories are, up to isomorphism, those with only unary operations.
  ∀ (O : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v) (one) (comp),
    IsColoredOperad O Mul one comp →
    ((∀ (I : Type w) [Finite I] (X : I → O) (Y : O), (¬ ∃ i : I, ∀ i', i' = i) →
        IsEmpty (Mul I X Y)) ↔
      ∃ (C : Type u) (_ : Category.{v} C) (Mul' : _) (one' : _) (comp' : _) (κ : _),
        IsOperadOf C Mul' one' comp' κ ∧
        ∃ (F : C ≃ O) (Φ : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
            Mul' I X Y → Mul I (fun i ↦ F (X i)) (F Y)),
          IsMorphism C O Mul' Mul one' one comp' comp F Φ ∧
          ∀ (I : Type w) [Finite I] (X : I → C) (Y : C),
            Function.Bijective (Φ : Mul' I X Y → Mul I (fun i ↦ F (X i)) (F Y)))
