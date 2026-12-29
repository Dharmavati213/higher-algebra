module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

/-!
# Colored operads

A colored operad has a type `O` of colors and, for every finite type `I`, family `X : I → O` and
color `Y`, a type `Mul I X Y` of operations with inputs `X` and output `Y`. The structure
`ColoredOperad O Mul` contains the units, the composition, two unit laws and associativity.

Composition is taken along a map of finite types `I → J`. The map is given by a family `F` of
types over `J` and a bijection `e` from the disjoint union of the `F j` to `I`. So `F j` may be any
type that is in bijection with the fiber over `j`. The colors on `F j` are given separately,
with a proof that they are the restricted ones.

Composition with units changes the index type of an operation along a bijection. This is
`ColoredOperad.relabel`. The file proves that relabelling is functorial and commutes with
composition in each of its arguments. These rules are used to compare compositions that are written
with different fibers.
-/

@[expose] public section

universe u v w

namespace HigherAlgebra

/-- A colored operad with colors `O` and operations `Mul`. Operations are indexed by finite types.
Composition is taken along a map whose fibers are given up to bijection. -/
@[ext]
structure ColoredOperad (O : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v) where
  /-- The unit of a color. -/
  one : ∀ X : O, Mul PUnit (fun _ ↦ X) X
  /-- Composition along the map `I → J` that sends `e ⟨j, a⟩` to `j`. -/
  comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
    (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
    (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z
  /-- The unit law for a unit on the outside. -/
  comp_one : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
    comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ φ) (one Y) = φ
  /-- The unit law for units on the inside. -/
  one_comp : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
    comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl) (fun i ↦ one (X i)) φ = φ
  /-- Associativity for `I → J → K`. Here `g` and `f` give the two maps and `h` gives their
  composite. The bijection `r k` gives the map between the fibers over `k`. -/
  assoc : ∀ {I J K : Type w} [Finite I] [Finite J] [Finite K] {G : J → Type w} {F H : K → Type w}
    [∀ j, Finite (G j)] [∀ k, Finite (F k)] [∀ k, Finite (H k)]
    (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
    (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k)
    (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
    {W : I → O} {X : J → O} {Y : K → O} {Z : O} (φ : ∀ j, Mul (G j) (fun x ↦ W (g ⟨j, x⟩)) (X j))
    (ψ : ∀ k, Mul (F k) (fun a ↦ X (f ⟨k, a⟩)) (Y k)) (χ : Mul K Y Z),
    comp h (fun _ _ ↦ rfl) (fun k ↦
      comp (r k) (fun a x ↦ congrArg W (hr k a x)) (fun a ↦ φ (f ⟨k, a⟩)) (ψ k)) χ =
    comp g (fun _ _ ↦ rfl) φ (comp f (fun _ _ ↦ rfl) ψ χ)

namespace ColoredOperad

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v}
  (C : ColoredOperad O Mul)

/-- Change the index set of an operation along a bijection. This is composition with units. -/
def relabel {I I' : Type w} [Finite I] [Finite I'] (σ : I ≃ I') {X : I → O} {X' : I' → O} {Y : O}
    (h : ∀ i, X i = X' (σ i)) (φ : Mul I' X' Y) : Mul I X Y :=
  C.comp ((Equiv.sigmaPUnit I').trans σ.symm) (fun i _ ↦ by simp [h]) (fun i ↦ C.one (X' i)) φ

/-- Associativity when the families of colors on the fibers are only propositionally the restricted
ones. The inner operations are compared by `HEq`. -/
theorem assoc_of_heq {I J K : Type w} [Finite I] [Finite J] [Finite K] {G : J → Type w}
    {F H : K → Type w} [∀ j, Finite (G j)] [∀ k, Finite (F k)] [∀ k, Finite (H k)]
    (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
    (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k) (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
    {W : I → O} {X : J → O} {Y : K → O} {Z : O} {WG : ∀ j, G j → O} {WF : ∀ k, F k → O}
    {WH : ∀ k, H k → O} (hG : ∀ j x, WG j x = W (g ⟨j, x⟩)) (hF : ∀ k a, WF k a = X (f ⟨k, a⟩))
    (hH : ∀ k b, WH k b = W (h ⟨k, b⟩)) (hGH : ∀ k a x, WG (f ⟨k, a⟩) x = WH k (r k ⟨a, x⟩))
    (φ : ∀ j, Mul (G j) (WG j) (X j)) (φ' : ∀ k a, Mul (G (f ⟨k, a⟩)) (WG (f ⟨k, a⟩)) (WF k a))
    (hφ : ∀ k a, HEq (φ' k a) (φ (f ⟨k, a⟩))) (ψ : ∀ k, Mul (F k) (WF k) (Y k)) (χ : Mul K Y Z) :
    C.comp h hH (fun k ↦ C.comp (r k) (hGH k) (φ' k) (ψ k)) χ =
      C.comp g hG φ (C.comp f hF ψ χ) := by
  obtain rfl : WG = fun j x ↦ W (g ⟨j, x⟩) := by ext; apply hG
  obtain rfl : WF = fun j x ↦ X (f ⟨j, x⟩) := by ext; apply hF
  obtain rfl : WH = fun j x ↦ W (h ⟨j, x⟩) := by ext; apply hH
  obtain rfl : φ' = fun k a ↦ φ (f ⟨k, a⟩) := by ext k a; exact eq_of_heq (hφ k a)
  exact C.assoc g f h r hr φ ψ χ

private theorem apply_cast_eq {J' : Type w} {F : J' → Type w} (W : ∀ j, F j → O) {k k' : J'}
    (hk : k' = k) (x : F k') : W k' x = W k (cast (congrArg F hk) x) := by subst hk; rfl

private theorem comp_one_of_heq {I I' : Type w} [Finite I] [Finite I']
    (e : (Σ _ : PUnit.{w+1}, I') ≃ I) {X : I → O} {W : PUnit → I' → O}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩)) {Y : O} (φ : Mul I X Y) (hI : I' = I)
    (he : ∀ a, HEq (e ⟨⟨⟩, a⟩) a) (φ' : ∀ j, Mul I' (W j) Y) (hφ : HEq (φ' ⟨⟩) φ) :
    C.comp e h φ' (C.one Y) = φ := by
  subst hI
  obtain rfl : e = Equiv.uniqueSigma fun _ : PUnit ↦ I' := by
    ext ⟨⟨⟩, a⟩; exact eq_of_heq (he a)
  obtain rfl : W = fun _ ↦ X := by ext j a; exact h j a
  obtain rfl : φ' = fun _ ↦ φ := by ext ⟨⟩; exact eq_of_heq hφ
  exact C.comp_one φ

private theorem one_comp_of_forall_eq {I : Type w} [Finite I] (e : (Σ _ : I, PUnit.{w+1}) ≃ I)
    {X : I → O} {Y : O} (he : ∀ i, e ⟨i, ⟨⟩⟩ = i) (h : ∀ j a, X j = X (e ⟨j, a⟩)) (φ : Mul I X Y) :
    C.comp e h (fun i ↦ C.one (X i)) φ = φ := by
  obtain rfl : e = Equiv.sigmaPUnit I := by ext ⟨i, ⟨⟩⟩; exact he i
  exact C.one_comp φ

/-- Relabelling along the identity does nothing. -/
theorem relabel_eq_self {I : Type w} [Finite I] (σ : I ≃ I) (hσ : ∀ i, σ i = i) {X : I → O} {Y : O}
    (h : ∀ i, X i = X (σ i)) (φ : Mul I X Y) : C.relabel σ h φ = φ := by
  obtain rfl : σ = Equiv.refl I := Equiv.ext hσ
  exact C.one_comp_of_forall_eq _ (fun _ ↦ rfl) _ φ

/-- Relabelling the inner operations is the same as changing the fibers of the decomposition. -/
theorem comp_relabel_left {I J : Type w} [Finite I] [Finite J] {F F' : J → Type w}
    [∀ j, Finite (F j)]
    [∀ j, Finite (F' j)] (e : (Σ j, F j) ≃ I) (e' : (Σ j, F' j) ≃ I) (σ : ∀ j, F' j ≃ F j)
    (hσ : ∀ j a, e ⟨j, σ j a⟩ = e' ⟨j, a⟩) {X : I → O} {W : ∀ j, F j → O} {W' : ∀ j, F' j → O}
    {Y : J → O} {Z : O} (hW : ∀ j a, W j a = X (e ⟨j, a⟩)) (hW' : ∀ j a, W' j a = X (e' ⟨j, a⟩))
    (h : ∀ j a, W' j a = W j (σ j a)) (φ : ∀ j, Mul (F j) (W j) (Y j)) (ψ : Mul J Y Z) :
    C.comp e' hW' (fun j ↦ C.relabel (σ j) (h j) (φ j)) ψ = C.comp e hW φ ψ := by
  obtain rfl : W = fun j a ↦ X (e ⟨j, a⟩) := by ext; apply hW
  rw [← C.one_comp (C.comp e hW φ ψ)]
  exact C.assoc_of_heq (G := fun _ ↦ PUnit) (Equiv.sigmaPUnit I) e e'
    (fun k ↦ (Equiv.sigmaPUnit (F k)).trans (σ k).symm)
    (by intro k a x; simp [← hσ]) _ _ _ _ (fun i ↦ C.one (X i)) (fun _ _ ↦ C.one _)
    (fun _ _ ↦ HEq.rfl) _ _

/-- Relabelling a composite is the same as changing the total index set of the decomposition. -/
theorem relabel_comp {I I' J : Type w} [Finite I] [Finite I'] [Finite J] {F : J → Type w}
    [∀ j, Finite (F j)] (σ : I ≃ I') (e : (Σ j, F j) ≃ I') (e' : (Σ j, F j) ≃ I)
    (he : ∀ p, σ (e' p) = e p) {X : I → O} {X' : I' → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O}
    (h : ∀ i, X i = X' (σ i)) (hW : ∀ j a, W j a = X' (e ⟨j, a⟩))
    (hW' : ∀ j a, W j a = X (e' ⟨j, a⟩)) (φ : ∀ j, Mul (F j) (W j) (Y j)) (ψ : Mul J Y Z) :
    C.relabel σ h (C.comp e hW φ ψ) = C.comp e' hW' φ ψ := by
  obtain rfl : W = fun j a ↦ X' (e ⟨j, a⟩) := by ext; apply hW
  refine (C.assoc_of_heq (G := fun _ ↦ PUnit) ((Equiv.sigmaPUnit I').trans σ.symm) e e'
    (fun k ↦ (Equiv.sigmaPUnit (F k)))
    (by intro k a x; simp [← he]) _ _ hW' (fun _ _ _ ↦ rfl) _ (fun _ _ ↦ C.one _)
      (fun _ _ ↦ HEq.rfl) _ _).symm.trans ?_
  congr 1
  ext k
  exact C.one_comp _

/-- Relabelling the outer operation is the same as reindexing the family of inner operations. -/
theorem comp_relabel_right {I J J' : Type w} [Finite I] [Finite J] [Finite J'] {F : J' → Type w}
    [∀ j, Finite (F j)] (τ : J ≃ J') (e : (Σ j, F (τ j)) ≃ I) (e' : (Σ j, F j) ≃ I)
    (he : ∀ j a, e ⟨j, a⟩ = e' ⟨τ j, a⟩) {X : I → O} {W : ∀ j, F j → O} {Y : J' → O} {Z : O}
    (hW : ∀ j a, W (τ j) a = X (e ⟨j, a⟩)) (hW' : ∀ j a, W j a = X (e' ⟨j, a⟩))
    (φ : ∀ j, Mul (F j) (W j) (Y j)) (ψ : Mul J' Y Z) :
    C.comp e hW (fun j ↦ φ (τ j)) (C.relabel (X := fun j ↦ Y (τ j)) τ (fun _ ↦ rfl) ψ) =
      C.comp e' hW' φ ψ := by
  have hk (k : J') : τ (τ.symm k) = k := τ.apply_symm_apply k
  refine (C.assoc_of_heq (G := fun j ↦ F (τ j)) (H := F) e ((Equiv.sigmaPUnit J').trans τ.symm) e'
    (fun k ↦ (Equiv.uniqueSigma fun _ : PUnit ↦ F (τ (τ.symm k))).trans
      (Equiv.cast (congrArg F (hk k))))
    ?_ _ (fun k _ ↦ congrArg Y (hk k).symm) hW' ?_ (fun j ↦ φ (τ j))
      (fun k _ ↦ cast (congrArg (Mul (F (τ (τ.symm k))) (W _)) (congrArg Y (hk k)))
        (φ (τ (τ.symm k))))
      (fun k _ ↦ cast_heq _ _) _ _).symm.trans ?_
  · intro k a x
    rw [he]
    refine congrArg e' ?_
    exact Sigma.ext (hk k) (cast_heq _ _).symm
  · intro k a x
    exact apply_cast_eq W (hk k) x
  · congr 1
    ext k
    refine C.comp_one_of_heq _ _ _ (congrArg F (hk k)) (fun a ↦ cast_heq _ _) _ ?_
    refine (cast_heq _ _).trans ?_
    rw [hk k]

/-- Relabelling is functorial. -/
theorem relabel_relabel {I J K : Type w} [Finite I] [Finite J] [Finite K] (σ : I ≃ J) (τ : J ≃ K)
    (ρ : I ≃ K) (hρ : ∀ i, ρ i = τ (σ i)) {X : I → O} {X' : J → O} {X'' : K → O} {Y : O}
    (h : ∀ i, X i = X' (σ i)) (h' : ∀ j, X' j = X'' (τ j)) (h'' : ∀ i, X i = X'' (ρ i))
    (φ : Mul K X'' Y) : C.relabel σ h (C.relabel τ h' φ) = C.relabel ρ h'' φ := by
  obtain rfl : ρ = σ.trans τ := Equiv.ext hρ
  obtain rfl : X' = fun j ↦ X'' (τ j) := by ext; apply h'
  obtain rfl : X = fun j ↦ X'' (τ (σ j)) := by ext; apply h
  exact C.relabel_comp σ ((Equiv.sigmaPUnit K).trans τ.symm)
    ((Equiv.sigmaPUnit K).trans (σ.trans τ).symm) (fun _ ↦ by simp) (fun _ ↦ rfl) _ _ _ φ

/-- Relabelling along two mutually inverse bijections does nothing. -/
theorem relabel_relabel_cancel {I J : Type w} [Finite I] [Finite J] (σ : I ≃ J) (τ : J ≃ I)
    (hτ : ∀ i, τ (σ i) = i) {X : I → O} {X' : J → O} {Y : O} (h : ∀ i, X i = X' (σ i))
    (h' : ∀ j, X' j = X (τ j)) (φ : Mul I X Y) : C.relabel σ h (C.relabel τ h' φ) = φ :=
  (C.relabel_relabel σ τ (Equiv.refl _) (fun i ↦ (hτ i).symm) h h' (fun _ ↦ rfl) φ).trans
    (C.relabel_eq_self _ (fun _ ↦ rfl) _ φ)

/-- Relabelling along a bijection and then along its inverse does nothing. -/
theorem relabel_symm_relabel {I J : Type w} [Finite I] [Finite J] (σ : I ≃ J) {X : I → O}
    {X' : J → O} {Y : O}
    (h : ∀ i, X i = X' (σ i)) (h' : ∀ j, X' j = X (σ.symm j)) (φ : Mul J X' Y) :
    C.relabel σ.symm h' (C.relabel σ h φ) = φ :=
  C.relabel_relabel_cancel σ.symm σ (by simp) h' h φ

/-- Relabelling along a bijection is a bijection on operations. -/
theorem relabel_bijective {I J : Type w} [Finite I] [Finite J] (σ : I ≃ J) {X : I → O} {X' : J → O}
    {Y : O} (h : ∀ i, X i = X' (σ i)) : Function.Bijective (C.relabel (Y := Y) σ h) :=
  have h' : ∀ j, X' j = X (σ.symm j) := fun j ↦ by simp [h]
  Function.bijective_iff_has_inverse.2 ⟨C.relabel σ.symm h', C.relabel_symm_relabel σ h h',
    C.relabel_symm_relabel σ.symm h' h⟩

/-- Composing one operation with a unit on the outside is relabelling. -/
theorem comp_one_eq_relabel {I : Type w} [Finite I] {F : PUnit.{w+1} → Type w} [∀ j, Finite (F j)]
    (e : (Σ j, F j) ≃ I) (σ : I ≃ F ⟨⟩) (hσ : ∀ i, e ⟨⟨⟩, σ i⟩ = i) {X : I → O}
    {W : ∀ j, F j → O} {Y : O} (hW : ∀ j a, W j a = X (e ⟨j, a⟩)) (h : ∀ i, X i = W ⟨⟩ (σ i))
    (φ : ∀ j, Mul (F j) (W j) Y) :
    C.comp e hW φ (C.one Y) = C.relabel σ h (φ ⟨⟩) := by
  refine (C.comp_relabel_left (F' := fun _ ↦ I) e (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ ↦ σ)
    (fun j a ↦ hσ a) hW (fun _ _ ↦ rfl) (fun _ i ↦ h i) φ (C.one Y)).symm.trans ?_
  exact C.comp_one (C.relabel σ h (φ ⟨⟩))

/-- Composing relabelled units with an operation is relabelling. -/
theorem comp_relabel_one {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
    (e : (Σ j, F j) ≃ I) (τ : I ≃ J) (hτ : ∀ j a, τ (e ⟨j, a⟩) = j) (σ : ∀ j, F j ≃ PUnit.{w+1})
    {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O} (hW : ∀ j a, W j a = X (e ⟨j, a⟩))
    (hσ : ∀ j a, W j a = Y j) (h : ∀ i, X i = Y (τ i)) (ψ : Mul J Y Z) :
    C.comp e hW (fun j ↦ C.relabel (σ j) (hσ j) (C.one (Y j))) ψ = C.relabel τ h ψ :=
  C.comp_relabel_left (F := fun _ ↦ PUnit) ((Equiv.sigmaPUnit J).trans τ.symm) e σ
    (fun j a ↦ by simp [← hτ j a]) _ hW _ _ ψ

/-- The bijection from the standard one-element type to a type with the only element `j₀`. -/
def pointEquiv {J : Type w} (j₀ : J) (hj : ∀ j, j = j₀) : PUnit.{w+1} ≃ J :=
  ⟨fun _ ↦ j₀, fun _ ↦ ⟨⟩, fun _ ↦ rfl, fun j ↦ (hj j).symm⟩

/-- Composition over any one-element type, written over the standard one. -/
theorem comp_eq_of_forall_eq {I J : Type w} [Finite I] [Finite J] {F : J → Type w}
    [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) (j₀ : J) (hj : ∀ j, j = j₀)
    (e₀ : (Σ _ : PUnit.{w+1}, F j₀) ≃ I) (he : ∀ a, e₀ ⟨⟨⟩, a⟩ = e ⟨j₀, a⟩)
    {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O}
    (hW : ∀ j a, W j a = X (e ⟨j, a⟩)) (hW' : ∀ (_ : PUnit) a, W j₀ a = X (e₀ ⟨⟨⟩, a⟩))
    (φ : ∀ j, Mul (F j) (W j) (Y j)) (ψ : Mul J Y Z) :
    C.comp e hW φ ψ = C.comp e₀ hW' (fun _ ↦ φ j₀)
      (C.relabel (X := fun _ ↦ Y j₀) (pointEquiv j₀ hj) (fun _ ↦ rfl) ψ) :=
  (C.comp_relabel_right (pointEquiv j₀ hj) e₀ e (fun _ a ↦ he a) _ hW φ ψ).symm

/-- Composition of two unary operations with arbitrary one-element index types. It is
the relabelling of the composite with the standard index type. -/
theorem comp_relabel_unary {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
    (e : (Σ j, F j) ≃ I) (j : J) (hj : ∀ j', j' = j) (a : ∀ j, F j) (ha : ∀ j a', a' = a j)
    (hi : ∀ i, i = e ⟨j, a j⟩) (X : I → O) (Y : J → O) (Z : O)
    (f : ∀ j, Mul PUnit (fun _ ↦ X (e ⟨j, a j⟩)) (Y j)) (g : Mul PUnit (fun _ ↦ Y j) Z) :
    C.comp e (fun _ _ ↦ rfl) (fun j ↦ C.relabel (X := fun a ↦ X (e ⟨j, a⟩))
        (pointEquiv (a j) (ha j)).symm (fun b ↦ by rw [ha j b]) (f j))
      (C.relabel (pointEquiv j hj).symm (fun j' ↦ by rw [hj j']) g) =
    C.relabel (pointEquiv (e ⟨j, a j⟩) hi).symm (fun i ↦ by rw [← hi i])
      (C.comp (Equiv.sigmaPUnit PUnit) (fun _ _ ↦ rfl) (fun _ ↦ f j) g) := by
  let e₀ : (Σ _ : PUnit.{w+1}, F j) ≃ I :=
    ⟨fun p ↦ e ⟨j, p.2⟩, fun i ↦ ⟨⟨⟩, a j⟩, fun p ↦ by
      obtain ⟨⟨⟩, b⟩ := p; exact Sigma.ext rfl (heq_of_eq (ha j b).symm), fun i ↦ (hi i).symm⟩
  refine (C.comp_eq_of_forall_eq e j hj e₀ (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _ _).trans
    ?_
  refine (congrArg (C.comp e₀ (fun _ _ ↦ rfl) _)
    ((C.relabel_relabel _ _ (Equiv.refl _) (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) g).trans
      (C.relabel_eq_self _ (fun _ ↦ rfl) _ g))).trans ?_
  refine Eq.trans ?_ (C.relabel_comp (pointEquiv (e ⟨j, a j⟩) hi).symm (Equiv.sigmaPUnit PUnit)
    ((Equiv.sigmaPUnit PUnit).trans (pointEquiv (e ⟨j, a j⟩) hi)) (fun _ ↦ rfl) _ (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) _ _).symm
  exact C.comp_relabel_left ((Equiv.sigmaPUnit PUnit).trans (pointEquiv (e ⟨j, a j⟩) hi)) e₀
    (fun _ ↦ (pointEquiv (a j) (ha j)).symm) (fun _ b ↦ by rw [ha j b]; rfl) _ _ _ _ _

end ColoredOperad

end HigherAlgebra
