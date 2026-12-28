module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u v w

namespace HASpec

/-- Higher Algebra, Example 2.1.1.21. For every colored operad, the nerve of its category of
operators with the projection to `N(Fin∗)` is an ∞-operad. The commutative, `E₀` and trivial
∞-operads of 2.1.1.18, 2.1.1.19 and 2.1.1.20 arise in this way.

`IsColoredOperad` is the definition of 2.1.1.1. `nerveOfOperators` contains the category of 2.1.1.7.
An object is a finite sequence of colors. A morphism is a map `α` of finite pointed sets with an
operation for each ordinary element `j` of the target, whose inputs are the colors at `α⁻¹{j}`.
`h` identifies the morphisms with these data, and `h_id` and `h_comp` give the identities and the
composition. They determine the category up to an isomorphism over `Fin∗` that fixes the objects.
`Q` is a property of the nerve with its projection. Both properties used for `Q` are invariant under
isomorphism over `N(Fin∗)`, so it does not matter that the statement only asks for one such category.

`isInfinityOperad` contains the conditions of 2.1.1.10. Condition (2) is asked for every choice of
coCartesian lifts of the maps `ρⁱ`. `mapOver x y f` is the part of the mapping space over `f`.

The source does not name the colored operads for the three examples. Here each has one color and at
most one operation in each arity. `arises P X p` takes one operation in the arities `n` with `P n`
and none in the others. It says that these sets form a colored operad, and that its ∞-operad is
isomorphic to `p : X ⟶ N(Fin∗)` over `N(Fin∗)`. The source does not say in which sense the examples
arise. An isomorphism over `N(Fin∗)` is our reading. The arities are as follows.
* All arities give the identity of `N(Fin∗)`.
* The arities 0 and 1 give the maps with at most one preimage for each ordinary element.
* The arity 1 gives the inert maps, with exactly one preimage for each ordinary element.

The colors and the operations may lie in different universes. The nerve and `N(Fin∗)` must lie in
one universe. So the index sets are taken in a universe that contains the colors and the operations.
This loses nothing, because every finite set has a copy in that universe. -/
def coloredOperadInfinityOperad : Prop :=
  -- The definition of a colored operad, with fibers given up to bijection.
  let IsColoredOperad (O : Type u) (Mul : ∀ (I : Type (max u v w)) [Finite I], (I → O) → O → Type v)
      (one : ∀ X : O, Mul PUnit (fun _ ↦ X) X)
      (comp : ∀ {I J : Type (max u v w)} [Finite I] [Finite J] {F : J → Type (max u v w)}
        [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z) :
      Prop :=
    (∀ {I : Type (max u v w)} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ φ) (one Y) = φ) ∧
    (∀ {I : Type (max u v w)} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl) (fun i ↦ one (X i)) φ = φ) ∧
    ∀ {I J K : Type (max u v w)} [Finite I] [Finite J] [Finite K] {G : J → Type (max u v w)}
      {F H : K → Type (max u v w)} [∀ j, Finite (G j)] [∀ k, Finite (F k)] [∀ k, Finite (H k)]
      (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
      (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k)
      (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
      {W : I → O} {X : J → O} {Y : K → O} {Z : O} (φ : ∀ j, Mul (G j) (fun x ↦ W (g ⟨j, x⟩)) (X j))
      (ψ : ∀ k, Mul (F k) (fun a ↦ X (f ⟨k, a⟩)) (Y k)) (χ : Mul K Y Z),
      comp h (fun _ _ ↦ rfl) (fun k ↦
        comp (r k) (fun a x ↦ congrArg W (hr k a x)) (fun a ↦ φ (f ⟨k, a⟩)) (ψ k)) χ =
      comp g (fun _ _ ↦ rfl) φ (comp f (fun _ _ ↦ rfl) ψ χ)
  -- The set `α⁻¹{j}`. It never contains the basepoint.
  let fiber {S T : FinitePointed.{max u v w}} (α : S ⟶ T) (j : ULift.{max u v w} (Fin T.arity)) :
      Type (max u v w) :=
    {i : ULift.{max u v w} (Fin S.arity) // α.toFun (some i) = some j}
  -- The fiber of `α ≫ β` over `k` is the union of the fibers of `α` over the fiber of `β`.
  let split {S T U : FinitePointed.{max u v w}} (α : S ⟶ T) (β : T ⟶ U)
      (k : ULift.{max u v w} (Fin U.arity)) : (Σ j : fiber β k, fiber α j.1) ≃ fiber (α ≫ β) k :=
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
  -- The property `Q` holds for the nerve of the category of operators and its map to `N(Fin∗)`.
  let nerveOfOperators (O : Type u)
      (Mul : ∀ (I : Type (max u v w)) [Finite I], (I → O) → O → Type v)
      (one : ∀ X : O, Mul PUnit (fun _ ↦ X) X)
      (comp : ∀ {I J : Type (max u v w)} [Finite I] [Finite J] {F : J → Type (max u v w)}
        [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z)
      (Q : ∀ (X : SSet.{max u v w}) [X.Quasicategory],
        (X ⟶ FinitePointed.nerve.{max u v w}) → Prop) : Prop :=
    let Obj : Type (max u v w) :=
      Σ S : FinitePointed.{max u v w}, ULift.{max u v w} (Fin S.arity) → O
    let Hom (A B : Obj) : Type (max u v w) :=
      Σ α : A.1 ⟶ B.1, ∀ j, Mul (fiber α j) (fun i ↦ A.2 i.1) (B.2 j)
    ∃ (_ : Category.{max u v w} Obj) (h : ∀ A B : Obj, (A ⟶ B) ≃ Hom A B)
      (h_id : ∀ A, h A A (𝟙 A) = ⟨𝟙 A.1, fun j ↦ comp ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ ⟨⟨⟩, ⟨⟩⟩,
        fun _ ↦ rfl, fun i ↦ Subtype.ext (Option.some.inj i.2).symm⟩ (fun _ _ ↦ rfl)
        (fun _ : PUnit ↦ one (A.2 j)) (one (A.2 j))⟩)
      (h_comp : ∀ (A B D : Obj) (f : A ⟶ B) (g : B ⟶ D), h A D (f ≫ g) =
        ⟨(h A B f).1 ≫ (h B D g).1, fun k ↦ comp (split (h A B f).1 (h B D g).1 k) (fun _ _ ↦ rfl)
          (fun j ↦ (h A B f).2 j.1) ((h B D g).2 k)⟩),
      let π : Obj ⥤ FinitePointed.{max u v w} :=
        { obj A := A.1
          map f := (h _ _ f).1
          map_id A := congrArg Sigma.fst (h_id A)
          map_comp f g := congrArg Sigma.fst (h_comp _ _ _ f g) }
      Q (nerve Obj) (nerveMap π)
  let inert {M N : FinitePointed.{max u v w}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{max u v w} (Fin N.arity),
      ∃! x : Option (ULift.{max u v w} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{max u v w}) (i : ULift.{max u v w} (Fin N.arity)) :
      N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{max u v w}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{max u v w}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{max u v w}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{max u v w}} (f : M ⟶ N) :
        Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{max u v w}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{max u v w}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{max u v w} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{max u v w}) ⟶
          ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{max u v w}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{max u v w}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{max u v w}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N →
        ∀ (z : ULift.{max u v w} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
          (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{max u v w})
      (z : ULift.{max u v w} (Fin N.arity) → X _⦋0⦌), (∀ i, over (z i) (FinitePointed.obj 1)) →
        ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
          over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  -- `p` is isomorphic to the nerve for the operad with one color and one operation in each
  -- arity `n` with `P n`.
  let arises (P : ℕ → Prop) (X : SSet.{max u v w}) (p : X ⟶ FinitePointed.nerve.{max u v w}) :
      Prop :=
    let Mul (I : Type (max u v w)) [Finite I] (_ : I → PUnit.{u + 1}) (_ : PUnit.{u + 1}) :
      Type v := ULift.{v} (PLift (P (Nat.card I)))
    ∃ one comp, IsColoredOperad PUnit Mul one comp ∧
      nerveOfOperators PUnit Mul one comp fun Y _ q ↦ ∃ e : Y ≅ X, e.hom ≫ p = q
  let atMostOne : MorphismProperty FinitePointed.{max u v w} := fun M N f ↦
    ∀ (i : ULift.{max u v w} (Fin N.arity)) (x y : Option (ULift.{max u v w} (Fin M.arity))),
      f.toFun x = some i → f.toFun y = some i → x = y
  let exactlyOne : MorphismProperty FinitePointed.{max u v w} := fun _ _ f ↦ inert f
  (∀ (O : Type u) (Mul : ∀ (I : Type (max u v w)) [Finite I], (I → O) → O → Type v) (one) (comp),
    IsColoredOperad O Mul one comp → nerveOfOperators O Mul one comp isInfinityOperad) ∧
  arises (fun _ ↦ True) FinitePointed.nerve (𝟙 _) ∧
  (∃ _ : atMostOne.IsMultiplicative,
    arises (· ≤ 1) (nerve (WideSubcategory atMostOne))
      (nerveMap (wideSubcategoryInclusion atMostOne))) ∧
  ∃ _ : exactlyOne.IsMultiplicative,
    arises (· = 1) (nerve (WideSubcategory exactlyOne))
      (nerveMap (wideSubcategoryInclusion exactlyOne))

end HASpec
