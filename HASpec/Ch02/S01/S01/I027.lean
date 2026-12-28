module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialNerve
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge SmallSimplicialCategory simplicialNerveFunctor
  thickeningEndpointPath)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u v

namespace HASpec

/-- Higher Algebra, Proposition 2.1.1.27. The operadic nerve of a fibrant simplicial colored operad
is an ∞-operad.

`IsSimplicialColoredOperad` is the definition of 2.1.1.3. Fibrant means that all simplicial sets of
operations are Kan complexes, as in 2.1.1.26. `T` is the simplicial category of 2.1.1.22, and its
simplicial nerve is the operadic nerve of 2.1.1.23. `p` is the projection to `N(Fin∗)` of 2.1.1.24.
It is given by its values on edges, which determine it.

The operadic nerve is a quasicategory, and `isInfinityOperad` contains the conditions of 2.1.1.10.
Condition (2) is asked for every choice of coCartesian lifts of the maps `ρⁱ`. `mapOver x y f` is
the part of the mapping space over `f`. Mapping spaces are the right mapping spaces of the nerve,
not the mapping spaces of the simplicial category.

The index sets lie in a universe that contains the colors and the operations, as in 2.1.1.23. -/
def operadicNerveInfinityOperad : Prop :=
  let Composition (O : Type u) (Mul : ∀ (I : Type (max u v)) [Finite I], (I → O) → O → SSet.{v}) :
      Type _ :=
    ∀ {n : SimplexCategoryᵒᵖ} {I J : Type (max u v)} [Finite I] [Finite J] {F : J → Type (max u v)}
      [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
      (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, (Mul (F j) (W j) (Y j)).obj n) →
        (Mul J Y Z).obj n → (Mul I X Z).obj n
  -- The definition of a simplicial colored operad. Operations are composed in each degree.
  let IsSimplicialColoredOperad (O : Type u)
      (Mul : ∀ (I : Type (max u v)) [Finite I], (I → O) → O → SSet.{v})
      (one : ∀ X : O, (Mul PUnit (fun _ ↦ X) X) _⦋0⦌) (comp : Composition O Mul) : Prop :=
    let unit (n : SimplexCategoryᵒᵖ) (X : O) : (Mul PUnit (fun _ ↦ X) X).obj n :=
      (Mul PUnit (fun _ ↦ X) X).map (n.unop.const ⦋0⦌ 0).op (one X)
    (∀ {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n) {I J : Type (max u v)} [Finite I] [Finite J]
      {F : J → Type (max u v)} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O}
      {W : ∀ j, F j → O} {Y : J → O} {Z : O} (h : ∀ j a, W j a = X (e ⟨j, a⟩))
      (φ : ∀ j, (Mul (F j) (W j) (Y j)).obj m) (ψ : (Mul J Y Z).obj m),
      (Mul I X Z).map s (comp e h φ ψ) =
        comp e h (fun j ↦ (Mul (F j) (W j) (Y j)).map s (φ j)) ((Mul J Y Z).map s ψ)) ∧
    ∀ n : SimplexCategoryᵒᵖ,
      (∀ {I : Type (max u v)} [Finite I] {X : I → O} {Y : O} (φ : (Mul I X Y).obj n),
        comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ φ) (unit n Y) = φ) ∧
      (∀ {I : Type (max u v)} [Finite I] {X : I → O} {Y : O} (φ : (Mul I X Y).obj n),
        comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl) (fun i ↦ unit n (X i)) φ = φ) ∧
      ∀ {I J K : Type (max u v)} [Finite I] [Finite J] [Finite K]
        {G : J → Type (max u v)} {F H : K → Type (max u v)} [∀ j, Finite (G j)] [∀ k, Finite (F k)]
        [∀ k, Finite (H k)]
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
  let fiber {S T : FinitePointed.{max u v}} (α : S ⟶ T) (j : ULift.{max u v} (Fin T.arity)) :
      Type (max u v) :=
    {i : ULift.{max u v} (Fin S.arity) // α.toFun (some i) = some j}
  -- The fiber of `α ≫ β` over `k` is the union of the fibers of `α` over the fiber of `β`.
  let split {S T U : FinitePointed.{max u v}} (α : S ⟶ T) (β : T ⟶ U)
      (k : ULift.{max u v} (Fin U.arity)) : (Σ j : fiber β k, fiber α j.1) ≃ fiber (α ≫ β) k :=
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
  let inert {M N : FinitePointed.{max u v}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{max u v} (Fin N.arity),
      ∃! x : Option (ULift.{max u v} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{max u v}) (i : ULift.{max u v} (Fin N.arity)) :
      N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{max u v}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{max u v}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{max u v}} (f : M ⟶ N) :
        Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{max u v}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{max u v}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{max u v} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{max u v}) ⟶
          ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{max u v}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{max u v}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{max u v}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N →
        ∀ (z : ULift.{max u v} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
          (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{max u v})
      (z : ULift.{max u v} (Fin N.arity) → X _⦋0⦌), (∀ i, over (z i) (FinitePointed.obj 1)) →
        ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
          over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  ∀ (O : Type u) (Mul : ∀ (I : Type (max u v)) [Finite I], (I → O) → O → SSet.{v}) (one)
    (comp), ∀ H : IsSimplicialColoredOperad O Mul one comp,
    (∀ (I : Type (max u v)) [Finite I] (X : I → O) (Y : O), (Mul I X Y).KanComplex) →
    let Obj : Type (max u v) :=
      Σ S : FinitePointed.{max u v}, ULift.{max u v} (Fin S.arity) → O
    let Map (A B : Obj) : SSet.{max u v} :=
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
    ∃ id_comp comp_id assoc,
      let T : SmallSimplicialCategory := @EnrichedCat.of SSet _ _ Obj
        { Hom := Map, id, comp := mul, id_comp, comp_id, assoc }
      ∃ (_ : (simplicialNerveFunctor.obj T).Quasicategory)
        (p : simplicialNerveFunctor.obj T ⟶ FinitePointed.nerve),
        (∀ s : (simplicialNerveFunctor.obj T) _⦋1⦌,
          let arrow : (Map (s.obj ⟨.up 0⟩) (s.obj ⟨.up 1⟩)) _⦋0⦌ := (s.map _ _).app _
            (ComposableArrows.mk₀ (thickeningEndpointPath _ _ (Fin.zero_le (1 : Fin 2))))
          p.app _ s = ComposableArrows.mk₁ arrow.1) ∧
        isInfinityOperad (simplicialNerveFunctor.obj T) p

end HASpec
