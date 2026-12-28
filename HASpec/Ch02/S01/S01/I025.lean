module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialNerve
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

open CategoryTheory HigherAlgebra HigherToposTheory MonoidalCategory Opposite
open scoped Simplicial

universe u v

/-- Higher Algebra, Remark 2.1.1.25. The fiber of the operadic nerve over `⟨1⟩` is the nerve of the
underlying simplicial category.

`IsSimplicialColoredOperad` is the definition of 2.1.1.3. `T` is the simplicial category of
2.1.1.22. The objects of the underlying simplicial category `T₁` are the colors, and its mapping
spaces are the simplicial sets of operations with one input. The composition is the one of 2.1.1.2
in each degree. The objects and the mapping spaces are copied with `ULift` to the universe of the
operadic nerve.

`p` is the projection of 2.1.1.24. It is given by its values on edges, which determine it. The fiber
product with `⟨1⟩` is expressed by a pullback square. The canonical isomorphism comes from the
simplicial functor `ι`. It sends a color to the sequence with this one color, and an operation to
the morphism over the identity of `⟨1⟩` with this one component. The composition with the unit in
`map` only changes the index set of the input to the fiber of the identity.

The index sets lie in a universe that contains the colors and the operations, as in 2.1.1.23. -/
@[expose] public def HASpec.operadicNerveFiber : Prop :=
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
    -- The underlying simplicial category, copied to the universe of the nerve.
    let Map₁ (X Y : ULift.{v} O) : SSet.{max u v} :=
      SSet.uliftFunctor.{u, v}.obj (Mul PUnit (fun _ ↦ X.down) Y.down)
    let mul₁ (X Y Z : ULift.{v} O) : Map₁ X Y ⊗ Map₁ Y Z ⟶ Map₁ X Z :=
      { app n := ↾fun p ↦
          ⟨comp (Equiv.sigmaPUnit PUnit) (fun _ _ ↦ rfl) (fun _ ↦ p.1.down) p.2.down⟩
        naturality _ _ s := by
          ext p
          exact congrArg ULift.up (H.1 s _ _ _ _).symm }
    -- The inclusion over `⟨1⟩`. It sends a color `X` to the sequence `X`.
    let obj (X : ULift.{v} O) : Obj := ⟨FinitePointed.obj 1, fun _ ↦ X.down⟩
    let map (X Y : ULift.{v} O) : Map₁ X Y ⟶ Map (obj X) (obj Y) :=
      { app n := ↾fun φ ↦ ⟨𝟙 _, fun j ↦ comp ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ ⟨⟨⟩, ⟨⟩⟩, fun _ ↦ rfl,
          fun i ↦ Subtype.ext (Option.some.inj i.2).symm⟩ (fun _ _ ↦ rfl)
          (fun _ : PUnit ↦ (Mul _ _ _).map (n.unop.const ⦋0⦌ 0).op (one X.down)) φ.down⟩
        naturality _ _ s := by
          ext φ
          · rfl
          · refine heq_of_eq (funext fun _ ↦ .trans ?_ (H.1 s _ _ _ _).symm)
            exact congrArg (fun x ↦ comp _ _ x _) (funext fun _ ↦
              Functor.map_comp_apply (Mul PUnit _ X.down) (SimplexCategory.const _ _ _).op s _) }
    ∃ id_comp comp_id assoc id_comp₁ comp_id₁ assoc₁ map_id map_comp,
      let T : SmallSimplicialCategory := @EnrichedCat.of SSet _ _ Obj
        { Hom := Map, id, comp := mul, id_comp, comp_id, assoc }
      let T₁ : SmallSimplicialCategory := @EnrichedCat.of SSet _ _ (ULift.{v} O)
        { Hom := Map₁, id X := (Map₁ X X).unitHomEquiv.symm ⟨one X.down⟩, comp := mul₁
          id_comp := id_comp₁, comp_id := comp_id₁, assoc := assoc₁ }
      let ι : T₁ ⟶ T := { obj, map, map_id, map_comp }
      -- The projection of 2.1.1.24, and the fiber over `⟨1⟩`.
      ∃ (p : simplicialNerveFunctor.obj T ⟶ FinitePointed.nerve) (q : _ ⟶ Δ[0]),
        (∀ s : (simplicialNerveFunctor.obj T) _⦋1⦌,
          let arrow : (Map (s.obj ⟨.up 0⟩) (s.obj ⟨.up 1⟩)) _⦋0⦌ := (s.map _ _).app _
            (ComposableArrows.mk₀ (thickeningEndpointPath _ _ (Fin.zero_le (1 : Fin 2))))
          p.app _ s = ComposableArrows.mk₁ arrow.1) ∧
        IsPullback (simplicialNerveFunctor.map ι) q p
          (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)))
