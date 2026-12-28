module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

universe u v w

/-- Higher Algebra, Definition 2.1.1.1. A colored operad has a type `O` of colors, a set `Mul I X Y`
of operations for every finite set `I`, family `X` of colors and color `Y`, a composition and
units. `IsColoredOperad` contains the two unit laws and associativity.

A map `I → J` with fibers `F j` is given by a bijection `e` from the disjoint union of the `F j` to
`I`. The map sends `e ⟨j, a⟩` to `j`. So a fiber can be any set with a bijection to the actual one.
The source uses this silently. It takes `I` as the fiber of `I → {∗}`, a one-element fiber as the
index set of an identity, and a fiber of `I → J` as a fiber of `I_k → J_k`. The unit of `X` is
indexed by `PUnit`. The equation in `comp` says that the colors `W j a` on a fiber are those
of `I`, which avoids transport. In the last axiom `g` and `f` give maps `I → J → K` and `h` gives
their composite. The bijection `r k` gives the map `I_k → J_k`, and `hr` determines it.

The source makes no claim about the definition. The statement is an addition. It compares the
definition with a second form, `IsLiteral`, which uses the actual fibers `{i // f i = j}`. That form
needs an operation `relabel`, which changes the index set along a bijection. Relabelling is
functorial and commutes with composition. The unit laws and associativity hold after the evident
relabellings. The claim is that each form determines the other. `Agree` gives the dictionary:
relabelling is composition with units, and the literal composition is a special case of `comp`.
In particular the permutations of `I` act on operations, as in 2.1.1.6. -/
@[expose] public def HASpec.coloredOperad : Prop :=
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
  -- The second form, with literal fibers and an explicit change of index set.
  let IsLiteral (O : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v)
      (one : ∀ X : O, Mul PUnit (fun _ ↦ X) X)
      (relabel : ∀ {I I' : Type w} [Finite I] [Finite I'] (σ : I ≃ I') {X : I → O} {X' : I' → O}
        {Y : O}, (∀ i, X i = X' (σ i)) → Mul I' X' Y → Mul I X Y)
      (comp : ∀ {I J : Type w} [Finite I] [Finite J] (f : I → J) {X : I → O} {Y : J → O} {Z : O},
        (∀ j, Mul {i // f i = j} (fun i ↦ X i) (Y j)) → Mul J Y Z → Mul I X Z) : Prop :=
    (∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      relabel (Equiv.refl I) (fun _ ↦ rfl) φ = φ) ∧
    (∀ {I J K : Type w} [Finite I] [Finite J] [Finite K] (σ : I ≃ J) (τ : J ≃ K) {X : K → O}
      {Y : O} (φ : Mul K X Y),
      relabel (X := fun i ↦ X (τ (σ i))) (σ.trans τ) (fun _ ↦ rfl) φ =
        relabel σ (fun _ ↦ rfl) (relabel (X := fun j ↦ X (τ j)) τ (fun _ ↦ rfl) φ)) ∧
    (∀ {I I' J J' : Type w} [Finite I] [Finite I'] [Finite J] [Finite J'] (σ : I ≃ I') (τ : J ≃ J')
      (f : I → J) (f' : I' → J') (h : ∀ i, f' (σ i) = τ (f i)) {X : I' → O} {Y : J' → O} {Z : O}
      (φ : ∀ j, Mul {i // f' i = j} (fun i ↦ X i) (Y j)) (ψ : Mul J' Y Z),
      comp f (X := fun i ↦ X (σ i)) (fun j ↦
        relabel (σ.subtypeEquiv fun i ↦ by rw [h, τ.apply_eq_iff_eq]) (fun _ ↦ rfl) (φ (τ j)))
        (relabel τ (fun _ ↦ rfl) ψ) = relabel σ (fun _ ↦ rfl) (comp f' φ ψ)) ∧
    (∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (fun _ : I ↦ PUnit.unit)
        (fun _ ↦ relabel (Equiv.subtypeUnivEquiv fun _ ↦ rfl) (fun _ ↦ rfl) φ) (one Y) = φ) ∧
    (∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (fun i : I ↦ i) (fun i ↦ relabel (Equiv.ofUnique {i' // i' = i} PUnit)
        (fun i' ↦ congrArg X i'.2) (one (X i))) φ = φ) ∧
    ∀ {I J K : Type w} [Finite I] [Finite J] [Finite K] (g : I → J) (f : J → K)
      {W : I → O} {X : J → O} {Y : K → O} {Z : O} (φ : ∀ j, Mul {i // g i = j} (fun i ↦ W i) (X j))
      (ψ : ∀ k, Mul {j // f j = k} (fun j ↦ X j) (Y k)) (χ : Mul K Y Z),
      comp (fun i ↦ f (g i)) (fun k ↦
        comp (fun i : {i // f (g i) = k} ↦ (⟨g i, i.2⟩ : {j // f j = k})) (fun j ↦
          relabel ⟨fun i ↦ (⟨i.1.1, congrArg Subtype.val i.2⟩ : {i // g i = j}),
            fun i ↦ ⟨⟨i.1, by rw [i.2, j.2]⟩, Subtype.ext i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
            (fun _ ↦ rfl) (φ j)) (ψ k)) χ = comp g φ (comp f ψ χ)
  ∀ (O : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v)
    (one : ∀ X : O, Mul PUnit (fun _ ↦ X) X),
    -- How the two forms correspond.
    let Agree (comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
          (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
          (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z)
        (relabel : ∀ {I I' : Type w} [Finite I] [Finite I'] (σ : I ≃ I') {X : I → O} {X' : I' → O}
          {Y : O}, (∀ i, X i = X' (σ i)) → Mul I' X' Y → Mul I X Y)
        (comp' : ∀ {I J : Type w} [Finite I] [Finite J] (f : I → J) {X : I → O} {Y : J → O} {Z : O},
          (∀ j, Mul {i // f i = j} (fun i ↦ X i) (Y j)) → Mul J Y Z → Mul I X Z) : Prop :=
      (∀ {I I' : Type w} [Finite I] [Finite I'] (σ : I ≃ I') {X : I → O} {X' : I' → O} {Y : O}
        (h : ∀ i, X i = X' (σ i)) (φ : Mul I' X' Y), relabel σ h φ =
          comp ((Equiv.sigmaPUnit I').trans σ.symm) (fun i _ ↦ by simp [h])
            (fun i ↦ one (X' i)) φ) ∧
      ∀ {I J : Type w} [Finite I] [Finite J] (f : I → J) {X : I → O} {Y : J → O} {Z : O}
        (φ : ∀ j, Mul {i // f i = j} (fun i ↦ X i) (Y j)) (ψ : Mul J Y Z),
        comp' f φ ψ = comp (Equiv.sigmaFiberEquiv f) (fun _ _ ↦ rfl) φ ψ
    (∀ comp, IsColoredOperad O Mul one comp →
      ∃ relabel comp', IsLiteral O Mul one relabel comp' ∧ Agree comp relabel comp') ∧
    ∀ relabel comp', IsLiteral O Mul one relabel comp' →
      ∃! comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
          (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
          (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z,
        IsColoredOperad O Mul one comp ∧ Agree comp relabel comp'
