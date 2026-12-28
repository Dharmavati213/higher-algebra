module

public import HigherAlgebra.FinitePointed.Defs
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

open CategoryTheory HigherAlgebra
open CategoryTheory.Functor (Fiber IsStronglyCocartesian)

universe u v w

/-- Higher Algebra, Construction 2.1.1.7. From a colored operad one builds a category over finite
pointed sets. An object of `Obj` is a finite sequence of colors. A morphism of `Hom` is a map `α` of
finite pointed sets with an operation for each ordinary element `j` of the target. The inputs of
that operation are the colors at the elements of `α⁻¹{j}`. `IsColoredOperad` is the definition
of 2.1.1.1.

The first claim is that this is a category. `h` identifies its morphisms with `Hom`, `h_id` gives
the identities and `h_comp` the composition. The component of `f ≫ g` at `k` is the composition of
the operad along the map from the fiber of the composite over `k` to the fiber of `g` over `k`.

The numbered construction ends here. The other claims are from the paragraph after it, which
recovers the colored operad from the projection `π`.
* The operations from `X₁, …, Xₙ` to `Y` are the morphisms `f` to the sequence `Y` with
  `π(f)⁻¹{∗} = {∗}`. This is `θ`. It takes identities to identities. It takes the composition of
  `ψ` with the components of `f` to `f ≫ θ ψ`. The components of `f` are read through `h`, so this
  gives the composition of the operad from the category together with `h`, not from `π` alone. The
  source only says that the composition can be recovered.
* The underlying category of 2.1.1.2 is equivalent to the fiber of `π` over `⟨1⟩`. This is `ι`.
* The fiber over `⟨n⟩` is equivalent to the `n`-fold power of the underlying category. This is `E`,
  in the direction from the power to the fiber. The natural family `t` of coCartesian lifts of `ρⁱ`
  shows that the functor of fibers given by `ρⁱ` becomes the projection to the factor `i`.

`HEq` appears only because the objects of a fiber are given with an equation in the base. -/
@[expose] public def HASpec.operatorCategory : Prop :=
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
  -- The basepoint is `none`. A map is active if only the basepoint goes to the basepoint.
  let active {S T : FinitePointed.{w}} (α : S ⟶ T) : Prop := α.toFun ⁻¹' {none} = {none}
  let ρ (n : ℕ) (i : ULift.{w} (Fin n)) : FinitePointed.obj.{w} n ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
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
  -- For an active map the fibers cover everything.
  let cover {S T : FinitePointed.{w}} (α : S ⟶ T) (hα : active α) :
      (Σ j, fiber α j) ≃ ULift.{w} (Fin S.arity) :=
    Equiv.ofBijective (fun p ↦ p.2.1) (by
      constructor
      · rintro ⟨j, i, hi⟩ ⟨j', i', hi'⟩ (rfl : i = i')
        obtain rfl : j = j' := Option.some.inj (hi.symm.trans hi')
        rfl
      · intro i
        cases hj : α.toFun (some i) with
        | none => cases (hα.subset hj : some i = none)
        | some j => exact ⟨⟨j, i, hj⟩, rfl⟩)
  ∀ (O : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v) (one) (comp),
    IsColoredOperad O Mul one comp →
    let Obj : Type (max u w) := Σ S : FinitePointed.{w}, ULift.{w} (Fin S.arity) → O
    let Hom (A B : Obj) : Type (max v w) :=
      Σ α : A.1 ⟶ B.1, ∀ j, Mul (fiber α j) (fun i ↦ A.2 i.1) (B.2 j)
    let single (X : O) : Obj := ⟨FinitePointed.obj 1, fun _ ↦ X⟩
    -- The morphism over the identity of `S` with unary components `φ j`.
    let vertical (S : FinitePointed.{w}) (X Y : ULift.{w} (Fin S.arity) → O)
        (φ : ∀ j, Mul PUnit (fun _ ↦ X j) (Y j)) : Hom ⟨S, X⟩ ⟨S, Y⟩ :=
      ⟨𝟙 S, fun j ↦ comp ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ ⟨⟨⟩, ⟨⟩⟩, fun _ ↦ rfl, fun i ↦ Subtype.ext
        (Option.some.inj i.2).symm⟩ (fun _ _ ↦ rfl) (fun _ : PUnit ↦ one (X j)) (φ j)⟩
    -- The category, with its morphism sets identified with `Hom`.
    ∃ (_ : Category.{max v w} Obj) (h : ∀ A B : Obj, (A ⟶ B) ≃ Hom A B)
      (h_id : ∀ A, h A A (𝟙 A) = vertical A.1 A.2 A.2 fun j ↦ one (A.2 j))
      (h_comp : ∀ (A B D : Obj) (f : A ⟶ B) (g : B ⟶ D), h A D (f ≫ g) =
        ⟨(h A B f).1 ≫ (h B D g).1, fun k ↦ comp (split (h A B f).1 (h B D g).1 k) (fun _ _ ↦ rfl)
          (fun j ↦ (h A B f).2 j.1) ((h B D g).2 k)⟩),
      let π : Obj ⥤ FinitePointed.{w} :=
        { obj A := A.1
          map f := (h _ _ f).1
          map_id A := congrArg Sigma.fst (h_id A)
          map_comp f g := congrArg Sigma.fst (h_comp _ _ _ f g) }
      -- Operations are the active morphisms to a single color, compatibly with composition.
      (∃ θ : ∀ (A : Obj) (Y : O), Mul (ULift.{w} (Fin A.1.arity)) A.2 Y ≃
          {f : A ⟶ single Y // active (π.map f)},
        (∀ Y, (θ (single Y) Y (comp
          ((Equiv.sigmaPUnit PUnit).trans (Equiv.ofUnique _ (ULift.{w} (Fin 1))))
          (fun _ _ ↦ rfl) (fun _ ↦ one Y) (one Y))).1 = 𝟙 (single Y)) ∧
        ∀ (A B : Obj) (Y : O) (f : A ⟶ B) (hf : active (π.map f))
          (ψ : Mul (ULift.{w} (Fin B.1.arity)) B.2 Y),
          (θ A Y (comp (cover (h A B f).1 hf) (fun _ _ ↦ rfl) (h A B f).2 ψ)).1 =
            f ≫ (θ B Y ψ).1) ∧
      -- The underlying category of `O`, and the fibers of `π` over `⟨1⟩` and `⟨n⟩`.
      ∃ (_ : Category.{v} O) (u : ∀ X Y : O, (X ⟶ Y) ≃ Mul PUnit (fun _ ↦ X) Y),
        (∀ X, u X X (𝟙 X) = one X) ∧
        (∀ (X Y Z : O) (f : X ⟶ Y) (g : Y ⟶ Z), u X Z (f ≫ g) =
          comp (Equiv.sigmaPUnit PUnit) (fun _ _ ↦ rfl) (fun _ ↦ u X Y f) (u Y Z g)) ∧
        ∃ ι : O ≌ Fiber π (FinitePointed.obj 1), (∀ X, (ι.functor.obj X).1 = single X) ∧
          (∀ (X Y : O) (f : X ⟶ Y), HEq (h _ _ (ι.functor.map f).1)
            (vertical (FinitePointed.obj 1) (fun _ ↦ X) (fun _ ↦ Y) fun _ ↦ u X Y f)) ∧
          ∀ n : ℕ, ∃ E : (ULift.{w} (Fin n) → O) ≌ Fiber π (FinitePointed.obj n),
            (∀ X, (E.functor.obj X).1 = ⟨FinitePointed.obj n, X⟩) ∧
            (∀ (X Y : ULift.{w} (Fin n) → O) (f : X ⟶ Y), HEq (h _ _ (E.functor.map f).1)
              (vertical (FinitePointed.obj n) X Y fun j ↦ u (X j) (Y j) (f j))) ∧
            ∀ i, ∃ t : E.functor ⋙ Fiber.fiberInclusion ⟶
                Pi.eval _ i ⋙ ι.functor ⋙ Fiber.fiberInclusion,
              ∀ X, IsStronglyCocartesian π (ρ n i) (t.app X)
