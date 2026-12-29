module

public import HigherAlgebra.ColoredOperad.Hom
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.End

/-!
# Colored operads with one color

For a color `c` of a colored operad, `C.EndOp c I` is the set of operations with inputs and output
`c`. If `c` is the only color, these are all operations. This file shows that the operad is then
determined by the sets of `n`-ary operations, the actions of the symmetric groups on them and the
substitution maps.

The structure `EndOpEquiv C D c c' θ` says that the bijections `θ n` between `n`-ary operations of
`C` and `D` respect the actions and the substitution maps. The main result is
`EndOpEquiv.existsUnique_isHom`. If `c` is the only color of `C`, then `θ` extends in exactly one
way to a morphism of colored operads.

The proof numbers the elements of each finite index set. By `endComp_eq_relabel`, every composition
is a relabelled substitution, so it is respected. It is not assumed that `θ 1` respects the unit.
This follows because a two-sided unit is unique.
-/

@[expose] public section

universe u u' v v' w

namespace HigherAlgebra

namespace ColoredOperad

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v}
  {O' : Type u'} {Mul' : ∀ (I : Type w) [Finite I], (I → O') → O' → Type v'}

/-! ### Operations with a single color -/

/-- The operations whose inputs and output have the color `c`. -/
abbrev EndOp (_ : ColoredOperad O Mul) (c : O) (I : Type w) [Finite I] : Type v :=
  Mul I (fun _ ↦ c) c

section EndOp

variable (C : ColoredOperad O Mul) {c : O} {I J : Type w} [Finite I] [Finite J]

/-- Composition of operations with a single color. -/
abbrev endComp {F : J → Type w} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I)
    (φ : ∀ j, C.EndOp c (F j)) (ψ : C.EndOp c J) : C.EndOp c I :=
  C.comp (X := fun _ ↦ c) (W := fun _ _ ↦ c) (Y := fun _ ↦ c) e (fun _ _ ↦ rfl) φ ψ

/-- Relabelling of operations with a single color. -/
abbrev endRelabel (σ : I ≃ J) (φ : C.EndOp c J) : C.EndOp c I :=
  C.relabel (X := fun _ ↦ c) (X' := fun _ ↦ c) σ (fun _ ↦ rfl) φ

/-- The bijection from the union of `m` blocks of sizes `n i` to the standard set with
`n 0 + n 1 + ⋯` elements. The blocks are numbered one after the other. -/
def finBlocks {m : ℕ} (n : Fin m → ℕ) :
    (Σ i : ULift.{w} (Fin m), ULift.{w} (Fin (n i.down))) ≃ ULift.{w} (Fin (∑ i, n i)) :=
  (Equiv.sigmaCongr Equiv.ulift fun _ ↦ Equiv.ulift).trans
    (finSigmaFinEquiv.trans Equiv.ulift.symm)

/-- A permutation of the standard set `Fin n`, in the universe of the index types. -/
abbrev uliftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : ULift.{w} (Fin n) ≃ ULift.{w} (Fin n) :=
  Equiv.ulift.trans (σ.trans Equiv.ulift.symm)

/-- The action of the symmetric group on `n`-ary operations. The input `i` of `φ` becomes the input
`σ i` of the result. -/
abbrev permAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (φ : C.EndOp c (ULift.{w} (Fin n))) :
    C.EndOp c (ULift.{w} (Fin n)) :=
  C.endComp ((Equiv.sigmaPUnit _).trans (uliftPerm σ)) (fun _ ↦ C.one c) φ

/-- The identity permutation acts trivially. -/
theorem permAct_one {n : ℕ} (φ : C.EndOp c (ULift.{w} (Fin n))) : C.permAct 1 φ = φ :=
  C.relabel_eq_self (X := fun _ ↦ c) (uliftPerm 1).symm (fun _ ↦ rfl) (fun _ ↦ rfl) φ

/-- A product of permutations acts as the composite of the actions. -/
theorem permAct_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (φ : C.EndOp c (ULift.{w} (Fin n))) :
    C.permAct (σ * τ) φ = C.permAct σ (C.permAct τ φ) :=
  (C.relabel_relabel (X := fun _ ↦ c) (X' := fun _ ↦ c) (X'' := fun _ ↦ c) (uliftPerm σ).symm
    (uliftPerm τ).symm (uliftPerm (σ * τ)).symm (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) φ).symm

/-- The substitution map. It puts `φ i` into the input `i` of `ψ` and numbers the inputs of the
result block by block. -/
abbrev subst {m : ℕ} (n : Fin m → ℕ) (ψ : C.EndOp c (ULift.{w} (Fin m)))
    (φ : ∀ i, C.EndOp c (ULift.{w} (Fin (n i)))) : C.EndOp c (ULift.{w} (Fin (∑ i, n i))) :=
  C.endComp (finBlocks n) (fun i ↦ φ i.down) ψ

/-- Every composition is a relabelled substitution, for given numberings `b` of `J` and `g` of the
fibers. -/
theorem endComp_eq_relabel {F : J → Type w} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {m : ℕ}
    (b : J ≃ ULift.{w} (Fin m)) (n : Fin m → ℕ)
    (g : ∀ i, F (b.symm i) ≃ ULift.{w} (Fin (n i.down))) (B : I ≃ ULift.{w} (Fin (∑ i, n i)))
    (hB : ∀ i a, B (e ⟨b.symm i, a⟩) = finBlocks n ⟨i, g i a⟩)
    (φ : ∀ j, C.EndOp c (F j)) (ψ : C.EndOp c J) :
    C.endComp e φ ψ = C.endRelabel B (C.subst n (C.endRelabel b.symm ψ)
      fun i ↦ C.endRelabel (g ⟨i⟩).symm (φ (b.symm ⟨i⟩))) := by
  let e₁ : (Σ i, F (b.symm i)) ≃ I := (Equiv.sigmaCongrLeft (β := F) b.symm).trans e
  let e₂ : (Σ i : ULift.{w} (Fin m), ULift.{w} (Fin (n i.down))) ≃ I := (finBlocks n).trans B.symm
  refine (C.comp_relabel_right (Y := fun _ ↦ c) (W := fun _ _ ↦ c) (X := fun _ ↦ c) b.symm e₁ e
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) φ ψ).symm.trans ?_
  refine Eq.trans ?_ (C.relabel_comp (X := fun _ ↦ c) B (finBlocks n) e₂ (fun _ ↦ by simp [e₂])
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _ _).symm
  refine (C.comp_relabel_left (Y := fun _ ↦ c) (X := fun _ ↦ c) (W := fun _ _ ↦ c)
    (W' := fun _ _ ↦ c) e₁ e₂ (fun i ↦ (g i).symm) (fun i a ↦ B.injective ?_) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun i ↦ φ (b.symm i)) _).symm
  exact (hB i _).trans (by simp [e₂])

/-- The unit of `c` as an operation indexed by the standard one-element set. -/
def stdOne (c : O) : C.EndOp c (ULift.{w} (Fin 1)) :=
  C.endRelabel (Equiv.ofUnique _ _) (C.one c)

private instance : Unique (ULift.{w} (Fin (∑ _ : Fin 1, 1))) :=
  (Equiv.ulift.trans (finCongr (by simp))).unique (β := Fin 1)

private theorem subst_stdOne (φ : C.EndOp c (ULift.{w} (Fin 1))) :
    C.subst (fun _ : Fin 1 ↦ 1) (C.stdOne c) (fun _ ↦ φ) =
      C.endRelabel (Equiv.ofUnique _ _) φ := by
  have : Unique (Σ _ : PUnit.{w+1}, ULift.{w} (Fin 1)) := (Equiv.uniqueSigma _).unique
  refine (C.comp_relabel_right (X := fun _ ↦ c) (Y := fun _ ↦ c) (W := fun _ _ ↦ c)
    (Equiv.ofUnique _ _) (F := fun _ ↦ ULift.{w} (Fin 1)) (finBlocks fun _ : Fin 1 ↦ 1)
    (Equiv.ofUnique _ _) (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ φ) (C.one c)).trans ?_
  exact C.comp_one_eq_relabel _ (Equiv.ofUnique _ _) (fun _ ↦ Subsingleton.elim _ _) _
    (fun _ ↦ rfl) _

private theorem stdOne_subst (φ : C.EndOp c (ULift.{w} (Fin 1))) :
    C.subst (fun _ : Fin 1 ↦ 1) φ (fun _ ↦ C.stdOne c) =
      C.endRelabel (Equiv.ofUnique _ _) φ :=
  C.comp_relabel_one (Y := fun _ ↦ c) (finBlocks fun _ : Fin 1 ↦ 1) (Equiv.ofUnique _ _)
    (fun _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ Equiv.ofUnique _ _) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) φ

end EndOp

/-! ### Bijections between the sets of `n`-ary operations -/

/-- The bijections `θ n` between the `n`-ary operations with the color `c` and those with the color
`c'` respect the actions of the symmetric groups and the substitution maps. -/
structure EndOpEquiv (C : ColoredOperad O Mul) (D : ColoredOperad O' Mul') (c : O) (c' : O')
    (θ : ∀ n : ℕ, C.EndOp c (ULift.{w} (Fin n)) ≃ D.EndOp c' (ULift.{w} (Fin n))) : Prop where
  /-- The actions of the symmetric groups are respected. -/
  permAct : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (φ : C.EndOp c (ULift.{w} (Fin n))),
    θ n (C.permAct σ φ) = D.permAct σ (θ n φ)
  /-- The substitution maps are respected. -/
  subst : ∀ (m : ℕ) (n : Fin m → ℕ) (ψ : C.EndOp c (ULift.{w} (Fin m)))
    (φ : ∀ i, C.EndOp c (ULift.{w} (Fin (n i)))),
    θ _ (C.subst n ψ φ) = D.subst n (θ m ψ) fun i ↦ θ (n i) (φ i)

namespace EndOpEquiv

variable {C : ColoredOperad O Mul} {D : ColoredOperad O' Mul'} {c : O} {c' : O'}
  {θ : ∀ n : ℕ, C.EndOp c (ULift.{w} (Fin n)) ≃ D.EndOp c' (ULift.{w} (Fin n))}

/-- The bijections respect relabelling. -/
theorem relabel (H : EndOpEquiv C D c c' θ) {n m : ℕ} (σ : ULift.{w} (Fin n) ≃ ULift.{w} (Fin m))
    (φ : C.EndOp c (ULift.{w} (Fin m))) :
    θ n (C.endRelabel σ φ) = D.endRelabel σ (θ m φ) := by
  obtain rfl : n = m := by
    simpa using Fintype.card_congr (Equiv.ulift.symm.trans (σ.trans Equiv.ulift))
  exact H.permAct n (Equiv.ulift.symm.trans (σ.trans Equiv.ulift)).symm φ

/-- The bijections respect the unit. This follows from the other conditions. -/
theorem stdOne (H : EndOpEquiv C D c c' θ) : θ 1 (C.stdOne c) = D.stdOne c' := by
  have h := H.subst 1 (fun _ ↦ 1) (C.stdOne c) (fun _ ↦ (θ 1).symm (D.stdOne c'))
  simp only [Equiv.apply_symm_apply] at h
  rw [subst_stdOne, H.relabel, Equiv.apply_symm_apply, stdOne_subst] at h
  exact ((D.relabel_bijective _ _).1 h).symm

/-- The number of elements of a finite type. -/
noncomputable def size (I : Type w) [Finite I] : ℕ := (Finite.exists_equiv_fin I).choose

/-- A numbering of a finite type. -/
noncomputable def numbering (I : Type w) [Finite I] : I ≃ ULift.{w} (Fin (size I)) :=
  (Finite.exists_equiv_fin I).choose_spec.some.trans Equiv.ulift.symm

variable (C D θ) in
/-- The extension of the bijections `θ n` to operations with any finite index type. -/
noncomputable def extend {I : Type w} [Finite I] (φ : C.EndOp c I) : D.EndOp c' I :=
  D.endRelabel (numbering I) (θ _ (C.endRelabel (numbering I).symm φ))

/-- The extension can be computed with any numbering of the index type. -/
theorem extend_eq (H : EndOpEquiv C D c c' θ) {I : Type w} [Finite I] {n : ℕ}
    (b : I ≃ ULift.{w} (Fin n)) (φ : C.EndOp c I) :
    extend C D θ φ = D.endRelabel b (θ _ (C.endRelabel b.symm φ)) := by
  have h : C.endRelabel (numbering I).symm φ =
      C.endRelabel ((numbering I).symm.trans b) (C.endRelabel b.symm φ) :=
    (C.relabel_relabel _ _ _ (fun _ ↦ by simp) _ _ (fun _ ↦ rfl) φ).symm
  change D.endRelabel (numbering I) (θ _ (C.endRelabel (numbering I).symm φ)) = _
  rw [h, H.relabel]
  exact D.relabel_relabel _ _ _ (fun _ ↦ by simp) _ _ (fun _ ↦ rfl) _

/-- The extension agrees with `θ`. -/
theorem extend_ulift_fin (H : EndOpEquiv C D c c' θ) (n : ℕ)
    (φ : C.EndOp c (ULift.{w} (Fin n))) : extend C D θ φ = θ n φ :=
  (H.extend_eq (Equiv.refl _) φ).trans ((D.relabel_eq_self _ (fun _ ↦ rfl) _ _).trans
    (congrArg _ (C.relabel_eq_self _ (fun _ ↦ rfl) _ _)))

/-- The relabelled extension of an operation is `θ` of the relabelled operation. -/
theorem relabel_extend (H : EndOpEquiv C D c c' θ) {I : Type w} [Finite I] {n : ℕ}
    (b : I ≃ ULift.{w} (Fin n)) (φ : C.EndOp c I) :
    D.endRelabel b.symm (extend C D θ φ) = θ n (C.endRelabel b.symm φ) := by
  rw [H.extend_eq b]
  exact D.relabel_symm_relabel b _ _ _

/-- The extension respects units. -/
theorem extend_one (H : EndOpEquiv C D c c' θ) : extend C D θ (C.one c) = D.one c' := by
  rw [H.extend_eq (Equiv.ofUnique _ (ULift.{w} (Fin 1)))]
  exact (congrArg _ H.stdOne).trans (D.relabel_relabel_cancel _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) _)

/-- The extension respects composition. -/
theorem extend_comp (H : EndOpEquiv C D c c' θ) {I J : Type w} [Finite I] [Finite J]
    {F : J → Type w} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) (φ : ∀ j, C.EndOp c (F j))
    (ψ : C.EndOp c J) : extend C D θ (C.endComp e φ ψ) =
      D.endComp e (fun j ↦ extend C D θ (φ j)) (extend C D θ ψ) := by
  let b := numbering J
  let n : Fin (size J) → ℕ := fun i ↦ size (F (b.symm ⟨i⟩))
  let g (i) : F (b.symm i) ≃ ULift.{w} (Fin (n i.down)) := numbering _
  let E := (Equiv.sigmaCongrLeft (β := F) b.symm).trans e
  let B : I ≃ ULift.{w} (Fin (∑ i, n i)) :=
    (E.symm.trans (Equiv.sigmaCongrRight g)).trans (finBlocks n)
  have hB : ∀ i a, B (e ⟨b.symm i, a⟩) = finBlocks n ⟨i, g i a⟩ := fun i a ↦
    congrArg (fun x ↦ finBlocks n (Equiv.sigmaCongrRight g x)) (E.symm_apply_apply ⟨i, a⟩)
  rw [C.endComp_eq_relabel e b n g B hB, D.endComp_eq_relabel e b n g B hB, H.extend_eq B,
    H.relabel_extend b]
  simp only [H.relabel_extend]
  refine congrArg _ (Eq.trans (congrArg (θ _) ?_) (H.subst _ n _ _))
  exact C.relabel_symm_relabel B _ _ _

/-- The extension is bijective. -/
theorem extend_bijective (I : Type w) [Finite I] :
    Function.Bijective (extend C D θ (I := I)) :=
  (D.relabel_bijective (numbering I) fun _ ↦ rfl).comp ((θ _).bijective.comp
    (C.relabel_bijective (numbering I).symm fun _ ↦ rfl))

variable (C D θ) in
/-- The extension of `θ` to all operations, if `c` is the only color of `C`. -/
noncomputable def extendHom (hc : ∀ X : O, X = c) {I : Type w} [Finite I] {X : I → O} {Y : O}
    (φ : Mul I X Y) : D.EndOp c' I :=
  extend C D θ (cast (congrArg₂ (Mul I) (funext fun i ↦ hc (X i)) (hc Y)) φ)

/-- The extension to all operations is a morphism of colored operads. -/
theorem isHom_extendHom (H : EndOpEquiv C D c c' θ) (hc : ∀ X : O, X = c) :
    IsHom C D (fun _ ↦ c') (fun φ ↦ extendHom C D θ hc φ) where
  one X := by
    obtain rfl := hc X
    exact H.extend_one
  comp {I J} _ _ {G} _ e {X W Y Z} h φ ψ := by
    obtain rfl : X = fun _ ↦ c := funext fun _ ↦ hc _
    obtain rfl : W = fun _ _ ↦ c := funext₂ fun _ _ ↦ hc _
    obtain rfl : Y = fun _ ↦ c := funext fun _ ↦ hc _
    obtain rfl := hc Z
    exact H.extend_comp e φ ψ

/-- A morphism that agrees with `θ` is the extension of `θ`. -/
theorem eq_extendHom (hc : ∀ X : O, X = c)
    {Φ : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O}, Mul I X Y → D.EndOp c' I}
    (hΦ : IsHom C D (fun _ ↦ c') Φ)
    (h : ∀ (n : ℕ) (φ : C.EndOp c (ULift.{w} (Fin n))), Φ φ = θ n φ)
    {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y) :
    Φ φ = extendHom C D θ hc φ := by
  obtain rfl : X = fun _ ↦ c := funext fun _ ↦ hc _
  obtain rfl := hc Y
  change _ = D.endRelabel (numbering I) (θ _ (C.endRelabel (numbering I).symm φ))
  rw [← h]
  refine Eq.trans ?_ (hΦ.relabel (numbering I) (X := fun _ ↦ Y) (X' := fun _ ↦ Y) (fun _ ↦ rfl) _)
  exact congrArg Φ (C.relabel_symm_relabel (numbering I).symm (fun _ ↦ rfl) (fun _ ↦ rfl) φ).symm

/-- A colored operad with one color is determined by its `n`-ary operations with the actions of the
symmetric groups and the substitution maps. Bijections `θ n` that respect these data extend in
exactly one way to a morphism of colored operads. By `bijective_of_isHom` this is bijective on all
operations. -/
theorem existsUnique_isHom (H : EndOpEquiv C D c c' θ) (hc : ∀ X : O, X = c) :
    ∃! Φ : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O}, Mul I X Y → D.EndOp c' I,
      IsHom C D (fun _ ↦ c') Φ ∧ ∀ (n : ℕ) (φ : C.EndOp c (ULift.{w} (Fin n))), Φ φ = θ n φ :=
  ⟨fun φ ↦ extendHom C D θ hc φ, ⟨H.isHom_extendHom hc, H.extend_ulift_fin⟩, fun Φ hΦ ↦ by
    funext I _ X Y φ
    exact eq_extendHom hc hΦ.1 hΦ.2 φ⟩

/-- If `c` is the only color of `C`, a morphism that extends `θ` is bijective on operations. -/
theorem bijective_of_isHom (hc : ∀ X : O, X = c)
    {Φ : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O}, Mul I X Y → D.EndOp c' I}
    (hΦ : IsHom C D (fun _ ↦ c') Φ)
    (h : ∀ (n : ℕ) (φ : C.EndOp c (ULift.{w} (Fin n))), Φ φ = θ n φ)
    (I : Type w) [Finite I] (X : I → O) (Y : O) :
    Function.Bijective (Φ : Mul I X Y → D.EndOp c' I) := by
  rw [show (Φ : Mul I X Y → D.EndOp c' I) = fun φ ↦ extendHom C D θ hc φ from
    funext fun φ ↦ eq_extendHom hc hΦ h φ]
  exact (extend_bijective I).comp (cast_bijective _)

end EndOpEquiv

end ColoredOperad

end HigherAlgebra
