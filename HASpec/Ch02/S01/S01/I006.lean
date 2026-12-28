module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

universe u v w

/-- Higher Algebra, Example 2.1.1.6. An operad is a colored operad with a single color. Its sets of
`n`-ary operations, with the actions of the symmetric groups and the substitution maps, determine it.

`IsColoredOperad` is the definition of 2.1.1.1 and `IsMorphism` is the notion of morphism used in
2.1.1.4. The only color is `c`. The set `ops n` of `n`-ary operations has the index set `1, …, n`,
which is `Fin n` in the universe of the index sets.

A permutation `σ` acts by composition with units, along the bijection `σ` of the index set. The input
`i` of `φ` becomes the input `σ i` of `σ • φ`. The first claim says that this is an action of the
symmetric group. The substitution map puts `φ i` into the input `i` of `ψ`. The inputs of the result
are numbered block by block, by Mathlib's `finSigmaFinEquiv`.

The second claim is that the structure is determined. Take two operads and bijections `θ n` between
their sets of `n`-ary operations, which respect the actions and the substitution maps. Then the `θ n`
extend in exactly one way to a morphism of colored operads, and this is an isomorphism. So all
operations for arbitrary finite index sets, with all their compositions, are determined. If the sets
and the maps are the same for both operads, take identities for `θ`.

The source does not list the unit in `ops 1` among the data. It is not a hypothesis here that `θ 1`
respects units. This is part of the conclusion, because a two-sided unit is unique. -/
@[expose] public def HASpec.singleColorOperad : Prop :=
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
  -- The `n`-ary operations of an operad with the single color `c`.
  let ops {O : Type u} (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v) (c : O) (n : ℕ) :
      Type v := Mul (ULift.{w} (Fin n)) (fun _ ↦ c) c
  -- The action of the symmetric group.
  let act {O : Type u} (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v)
      (one : ∀ X : O, Mul PUnit (fun _ ↦ X) X)
      (comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
        (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z)
      (c : O) {n : ℕ} (σ : Equiv.Perm (Fin n)) (φ : ops Mul c n) : ops Mul c n :=
    comp ((Equiv.sigmaPUnit _).trans (Equiv.ulift.trans (σ.trans Equiv.ulift.symm)))
      (fun _ _ ↦ rfl) (fun _ ↦ one c) φ
  -- The bijection from the union of `m` blocks of sizes `n i` to `1, …, n 1 + ⋯ + n m`.
  let blocks {m : ℕ} (n : Fin m → ℕ) :
      (Σ i : ULift.{w} (Fin m), ULift.{w} (Fin (n i.down))) ≃ ULift.{w} (Fin (∑ i, n i)) :=
    (Equiv.sigmaCongr Equiv.ulift fun _ ↦ Equiv.ulift).trans
      (finSigmaFinEquiv.trans Equiv.ulift.symm)
  -- The substitution map.
  let subst {O : Type u} (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v)
      (comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
        (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z)
      (c : O) {m : ℕ} (n : Fin m → ℕ) (ψ : ops Mul c m) (φ : ∀ i, ops Mul c (n i)) :
      ops Mul c (∑ i, n i) :=
    comp (blocks n) (fun _ _ ↦ rfl) (fun i ↦ φ i.down) ψ
  -- The symmetric group acts on the `n`-ary operations.
  (∀ (O : Type u) (Mul) (one) (comp), IsColoredOperad O Mul one comp →
    ∀ c : O, (∀ X : O, X = c) → ∀ (n : ℕ) (φ : ops Mul c n),
      act Mul one comp c 1 φ = φ ∧
      ∀ σ τ : Equiv.Perm (Fin n),
        act Mul one comp c (σ * τ) φ = act Mul one comp c σ (act Mul one comp c τ φ)) ∧
  -- The sets of operations, the actions and the substitution maps determine the operad.
  ∀ (O O' : Type u) (Mul) (one) (comp) (Mul') (one') (comp'),
    IsColoredOperad O Mul one comp → IsColoredOperad O' Mul' one' comp' →
    ∀ (c : O) (c' : O'), (∀ X : O, X = c) → (∀ X : O', X = c') →
    ∀ θ : ∀ n : ℕ, ops Mul c n ≃ ops Mul' c' n,
      (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (φ : ops Mul c n),
        θ n (act Mul one comp c σ φ) = act Mul' one' comp' c' σ (θ n φ)) →
      (∀ (m : ℕ) (n : Fin m → ℕ) (ψ : ops Mul c m) (φ : ∀ i, ops Mul c (n i)),
        θ _ (subst Mul comp c n ψ φ) = subst Mul' comp' c' n (θ m ψ) fun i ↦ θ (n i) (φ i)) →
      let IsExtension (Φ : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O},
          Mul I X Y → Mul' I (fun _ ↦ c') c') : Prop :=
        IsMorphism O O' Mul Mul' one one' comp comp' (fun _ ↦ c') Φ ∧
        ∀ (n : ℕ) (φ : ops Mul c n), Φ φ = θ n φ
      (∃! Φ : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O}, Mul I X Y → Mul' I (fun _ ↦ c') c',
        IsExtension Φ) ∧
      ∀ Φ : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O}, Mul I X Y → Mul' I (fun _ ↦ c') c',
        IsExtension Φ → ∀ (I : Type w) [Finite I] (X : I → O) (Y : O),
          Function.Bijective (Φ : Mul I X Y → Mul' I (fun _ ↦ c') c')
