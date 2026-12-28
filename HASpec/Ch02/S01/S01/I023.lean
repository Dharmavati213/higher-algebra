module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialNerve
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

open CategoryTheory HigherAlgebra HigherToposTheory MonoidalCategory Opposite
open scoped Simplicial

universe u v

/-- Higher Algebra, Definition 2.1.1.23. The operadic nerve of a simplicial colored operad is the
simplicial nerve `N` of its simplicial category of operators.

`IsSimplicialColoredOperad` is the definition of 2.1.1.3. `Obj`, `Map`, `id` and `mul` are the data
of 2.1.1.22, and the statement contains again that they form a simplicial category. The simplicial
nerve is that of the HTT library. An `n`-simplex is a simplicial functor from the thickened
`n`-simplex.

The source makes no claim about the definition. The description of the simplices of dimension at
most two is an addition. It also fixes the direction of the edges.
* A vertex is a finite sequence of colors.
* An edge from `A` to `B` is a vertex of `Map A B`. This is a map `α` of finite pointed sets with an
  operation for each ordinary element of the target.
* A triangle consists of its three vertices, of `f` and `g` on the short sides, and of an edge `t`
  of the mapping space that ends at the composite of `f` and `g`. The edge `t` starts at the long
  side of the triangle.

The colors and the operations may lie in different universes. The nerve must lie in one universe
with `N(Fin∗)`. So the index sets are taken in a universe that contains the colors and the
operations. This loses nothing, because every finite set has a copy in that universe. -/
@[expose] public def HASpec.operadicNerve : Prop :=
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
  ∀ (O : Type u) (Mul : ∀ (I : Type (max u v)) [Finite I], (I → O) → O → SSet.{v}) (one)
    (comp), ∀ H : IsSimplicialColoredOperad O Mul one comp,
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
      let _ : EnrichedCategory SSet Obj := { Hom := Map, id, comp := mul, id_comp, comp_id, assoc }
      let N : SSet.{max u v} := simplicialNerveFunctor.obj (EnrichedCat.of SSet Obj)
      -- The path `{i, j}`, and the edge from the path `{0, 2}` to the path `{0, 1, 2}`.
      let path {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) :
          (⟨.up i⟩ : SimplicialThickening (ULift.{max u v} (Fin (n + 1)))) ⟶ ⟨.up j⟩ :=
        thickeningEndpointPath _ _ h
      let step : path (n := 2) 0 2 (by decide) ⟶ path 0 1 (by decide) ≫ path 1 2 (by decide) :=
        InducedCategory.homMk (homOfLE (by rintro _ (rfl | rfl) <;>
          simp [path, SimplicialThickening.comp_I, thickeningEndpointPath]))
      -- The vertex `i` of a simplex, the map between two vertices, and the edge of a mapping space
      -- that belongs to a triangle.
      let ob {n : ℕ} (s : N _⦋n⦌) (i : Fin (n + 1)) : Obj := s.obj ⟨.up i⟩
      let ar {n : ℕ} (s : N _⦋n⦌) (i j : Fin (n + 1)) (h : i ≤ j) : (Map (ob s i) (ob s j)) _⦋0⦌ :=
        (s.map _ _).app _ (ComposableArrows.mk₀ (path i j h))
      let fill (s : N _⦋2⦌) : (Map (ob s 0) (ob s 2)) _⦋1⦌ :=
        (s.map _ _).app _ (ComposableArrows.mk₁ step)
      let triangle (s : N _⦋2⦌) :
          Σ A B D : Obj, (Map A B) _⦋0⦌ × (Map B D) _⦋0⦌ × (Map A D) _⦋1⦌ :=
        ⟨ob s 0, ob s 1, ob s 2, ar s 0 1 (by decide), ar s 1 2 (by decide), fill s⟩
      Function.Bijective (fun s : N _⦋0⦌ ↦ ob s 0) ∧
      Function.Bijective (fun s : N _⦋1⦌ ↦
        (⟨ob s 0, ob s 1, ar s 0 1 (by decide)⟩ : Σ A B : Obj, (Map A B) _⦋0⦌)) ∧
      Function.Injective triangle ∧
      (∀ (A B D : Obj) (f : (Map A B) _⦋0⦌) (g : (Map B D) _⦋0⦌) (t : (Map A D) _⦋1⦌),
        ⟨A, B, D, f, g, t⟩ ∈ Set.range triangle ↔ (Map A D).δ 0 t = (mul A B D).app _ (f, g)) ∧
      ∀ s : N _⦋2⦌, (Map _ _).δ 1 (fill s) = ar s 0 2 (by decide)
