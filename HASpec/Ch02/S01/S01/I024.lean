module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialNerve
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

open CategoryTheory HigherAlgebra HigherToposTheory MonoidalCategory Opposite
open scoped Simplicial

universe u v t

/-- Higher Algebra, Remark 2.1.1.24. The operadic nerve has a canonical map to `N(Fin∗)`, and this
makes it a functor from simplicial colored operads to simplicial sets over `N(Fin∗)`.

`IsSimplicialColoredOperad` is the definition of 2.1.1.3. `T a` is the simplicial category of
2.1.1.22 and `N a` its simplicial nerve, the operadic nerve of 2.1.1.23. The forgetful functor `π`
goes to `Fin∗` with constant mapping spaces. The nerve of that simplicial category is the ordinary
nerve, and `p a` is the resulting map to `N(Fin∗)`. As an added check, `p a` is the only map that
sends each edge of the operadic nerve to its underlying map of finite pointed sets.

The statement treats a family of simplicial colored operads, indexed by an arbitrary type `ι`. If
`ι` contains all of them, one gets the whole category in the source. A map in `Hom a b` consists of
a map of colors and of simplicial maps of operations that preserve units and composition. `NF F` is
the map of operadic nerves. It is a map over `N(Fin∗)`, and it is the nerve of the simplicial
functor that applies `F` to the colors and to the operations. The last two clauses say that the
identities and the composites of maps are again maps, and that `NF` preserves them.

The index sets lie in a universe that contains the colors and the operations, as in 2.1.1.23. -/
@[expose] public def HASpec.operadicNerveProjection : Prop :=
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
  ∀ (ι : Type t) (O : ι → Type u)
    (Mul : ∀ (a : ι) (I : Type (max u v)) [Finite I], (I → O a) → O a → SSet.{v})
    (one : ∀ a X, (Mul a PUnit (fun _ ↦ X) X) _⦋0⦌) (comp : ∀ a, Composition (O a) (Mul a)),
    ∀ H : ∀ a, IsSimplicialColoredOperad (O a) (Mul a) (one a) (comp a),
    -- The simplicial category of operators of the operad `a`.
    let Obj (a : ι) : Type (max u v) :=
      Σ S : FinitePointed.{max u v}, ULift.{max u v} (Fin S.arity) → O a
    let Map (a : ι) (A B : Obj a) : SSet.{max u v} :=
      { obj n := Σ α : A.1 ⟶ B.1, ∀ j, (Mul a (fiber α j) (fun i ↦ A.2 i.1) (B.2 j)).obj n
        map s := ↾fun p ↦ ⟨p.1, fun j ↦ (Mul a _ _ _).map s (p.2 j)⟩
        map_id _ := by
          ext p
          exacts [rfl, heq_of_eq (funext fun _ ↦ Functor.map_id_apply _ _ _)]
        map_comp _ _ := by
          ext p
          exacts [rfl, heq_of_eq (funext fun _ ↦ Functor.map_comp_apply _ _ _ _)] }
    let one' (a : ι) (A : Obj a) : 𝟙_ SSet ⟶ Map a A A :=
      (Map a A A).unitHomEquiv.symm ⟨𝟙 A.1, fun j ↦ comp a ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ ⟨⟨⟩, ⟨⟩⟩,
        fun _ ↦ rfl, fun i ↦ Subtype.ext (Option.some.inj i.2).symm⟩ (fun _ _ ↦ rfl)
        (fun _ : PUnit ↦ one a (A.2 j)) (one a (A.2 j))⟩
    let mul (a : ι) (A B D : Obj a) : Map a A B ⊗ Map a B D ⟶ Map a A D :=
      { app n := ↾fun p ↦ ⟨p.1.1 ≫ p.2.1, fun k ↦
          comp a (split p.1.1 p.2.1 k) (fun _ _ ↦ rfl) (fun j ↦ p.1.2 j.1) (p.2.2 k)⟩
        naturality _ _ s := by
          ext p
          exacts [rfl, heq_of_eq (funext fun _ ↦ ((H a).1 s _ _ _ _).symm)] }
    ∃ (id_comp : ∀ a (A B : Obj a), (λ_ (Map a A B)).inv ≫ one' a A ▷ _ ≫ mul a A A B = 𝟙 _)
      (comp_id : ∀ a (A B : Obj a), (ρ_ (Map a A B)).inv ≫ _ ◁ one' a B ≫ mul a A B B = 𝟙 _)
      (assoc : ∀ a (A B D E : Obj a), (α_ _ _ _).inv ≫ mul a A B D ▷ _ ≫ mul a A D E =
        _ ◁ mul a B D E ≫ mul a A B E),
      let T (a : ι) : SmallSimplicialCategory.{max u v} := @EnrichedCat.of SSet _ _ (Obj a)
        { Hom := Map a, id := one' a, comp := mul a
          id_comp := id_comp a, comp_id := comp_id a, assoc := assoc a }
      -- The forgetful functor to `Fin∗`, a simplicial category with constant mapping spaces.
      let π (a : ι) : T a ⟶ discreteSimplicialCategory (Cat.of FinitePointed.{max u v}) :=
        { obj A := A.1
          map A B :=
            { app _ := ↾Sigma.fst
              naturality _ _ s := by
                ext p
                exact (discreteSimplicialHom_restrict (C := Cat.of FinitePointed.{max u v})
                  (x := A.1) (y := B.1) s p.1).symm }
          map_id A := rfl
          map_comp A B D := rfl }
      let N (a : ι) : SSet.{max u v} := simplicialNerveFunctor.obj (T a)
      let p (a : ι) : N a ⟶ FinitePointed.nerve :=
        simplicialNerveFunctor.map (π a) ≫ (discreteSimplicialNerveIso FinitePointed).inv
      -- The maps of simplicial colored operads.
      let Hom (a b : ι) : Type _ :=
        {F : Σ c : O a → O b, ∀ (I : Type (max u v)) [Finite I] (X : I → O a) (Y : O a),
            Mul a I X Y ⟶ Mul b I (fun i ↦ c (X i)) (c Y) //
          (∀ X, (F.2 _ _ _).app _ (one a X) = one b (F.1 X)) ∧
          ∀ {n : SimplexCategoryᵒᵖ} {I J : Type (max u v)} [Finite I] [Finite J]
            {K : J → Type (max u v)} [∀ j, Finite (K j)] (e : (Σ j, K j) ≃ I) {X : I → O a}
            {W : ∀ j, K j → O a} {Y : J → O a} {Z : O a} (h : ∀ j x, W j x = X (e ⟨j, x⟩))
            (φ : ∀ j, (Mul a (K j) (W j) (Y j)).obj n) (ψ : (Mul a J Y Z).obj n),
            (F.2 _ _ _).app n (comp a e h φ ψ) = comp b e (fun j x ↦ congrArg F.1 (h j x))
              (fun j ↦ (F.2 _ _ _).app n (φ j)) ((F.2 _ _ _).app n ψ)}
      -- The morphism of the category of operators that belongs to an edge.
      let arrow {a : ι} (s : (N a) _⦋1⦌) : (Map a (s.obj ⟨.up 0⟩) (s.obj ⟨.up 1⟩)) _⦋0⦌ :=
        (s.map _ _).app _
          (ComposableArrows.mk₀ (thickeningEndpointPath _ _ (Fin.zero_le (1 : Fin 2))))
      let onObj {a b : ι} (F : Hom a b) (A : Obj a) : Obj b := ⟨A.1, fun i ↦ F.1.1 (A.2 i)⟩
      let onMap {a b : ι} (F : Hom a b) (A B : Obj a) : Map a A B ⟶ Map b (onObj F A) (onObj F B) :=
        { app n := ↾fun s ↦ ⟨s.1, fun j ↦ (F.1.2 _ _ _).app n (s.2 j)⟩
          naturality _ _ s := by
            ext x
            exacts [rfl, heq_of_eq (funext fun _ ↦ NatTrans.naturality_apply (F.1.2 _ _ _) s _)] }
      (∀ (a : ι) (q : N a ⟶ FinitePointed.nerve),
        q = p a ↔ ∀ s : (N a) _⦋1⦌, q.app _ s = ComposableArrows.mk₁ (arrow s).1) ∧
      ∃ NF : ∀ {a b : ι}, Hom a b → (Over.mk (p a) ⟶ Over.mk (p b)),
        (∀ {a b : ι} (F : Hom a b), ∃ map_id map_comp,
          (NF F).left = simplicialNerveFunctor.map (X := T a) (Y := T b)
            { obj := onObj F, map := onMap F, map_id, map_comp }) ∧
        (∀ a : ι, ∃ F : Hom a a, F.1 = ⟨fun X ↦ X, fun _ _ _ _ ↦ 𝟙 _⟩ ∧ NF F = 𝟙 _) ∧
        ∀ {a b c : ι} (F : Hom a b) (G : Hom b c), ∃ K : Hom a c,
          K.1 = ⟨fun X ↦ G.1.1 (F.1.1 X), fun _ _ _ _ ↦ F.1.2 _ _ _ ≫ G.1.2 _ _ _⟩ ∧
            NF K = NF F ≫ NF G
