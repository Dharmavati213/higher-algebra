module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter4.CofinalComposition

/-!
# Transport of families in a right fibration

Let `q : E ⟶ X` be a right fibration and `g : x ⟶ y` an edge of `X`. A family of points of `E` is a
map `A ⟶ E`. For two families `f'` over `x` and `f` over `y`, the predicate
`IsTransport q g f' f` says that there is a homotopy from `f'` to `f` that lies over `g` at every
point of `A`.

Every family over `y` has a transport along `g`. For a triangle of edges `a`, `b`, `c` in `X`,
transports along `b` and `a` compose to a transport along `c`. Conversely, if `f₁` and `f₀` are
transports of one family along `b` and `c`, then `f₀` is a transport of `f₁` along `a`. The proofs
extend a homotopy over a horn in `Δ[2]` to all of `A ⊗ Δ[2]`.
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd fst)
open LeanFormalizations.Quasicategories (rightFibrations)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B E X : SSet.{u}} {q : E ⟶ X} {x y z : X _⦋0⦌}

variable (q) in
/-- The family `f'` is a transport of the family `f` along the edge `g`: there is a homotopy from
`f'` to `f` over `g`. -/
@[expose] def IsTransport (g : Edge x y) (f' f : A ⟶ E) : Prop :=
  ∃ H : A ⊗ Δ[1] ⟶ E, ι₀ ≫ H = f' ∧ ι₁ ≫ H = f ∧
    H ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge

/-- Two homotopies over two sides of a triangle extend over the triangle. -/
private theorem exists_extension_horn (hq : rightFibrations q) {k : Fin 3} (hk : 0 < k)
    {a b : Fin 2} {j₁ j₂ : (Δ[1] : SSet.{u}) ⟶ Λ[2, k]}
    (po : IsPushout (stdSimplex.δ a) (stdSimplex.δ b) j₁ j₂) {H₁ H₂ : A ⊗ Δ[1] ⟶ E}
    (hH : A ◁ stdSimplex.δ a ≫ H₁ = A ◁ stdSimplex.δ b ≫ H₂) (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h₁ : H₁ ≫ q = snd _ _ ≫ (j₁ ≫ (horn 2 k).ι) ≫ σ)
    (h₂ : H₂ ≫ q = snd _ _ ≫ (j₂ ≫ (horn 2 k).ι) ≫ σ) :
    ∃ K : A ⊗ Δ[2] ⟶ E, A ◁ (j₁ ≫ (horn 2 k).ι) ≫ K = H₁ ∧ A ◁ (j₂ ≫ (horn 2 k).ι) ≫ K = H₂ ∧
      K ≫ q = snd _ _ ≫ σ := by
  have po' : IsPushout (A ◁ stdSimplex.δ a) (A ◁ stdSimplex.δ b) (A ◁ j₁) (A ◁ j₂) :=
    po.map (tensorLeft A)
  let d := po'.desc H₁ H₂ hH
  have hd₁ : A ◁ j₁ ≫ d = H₁ := po'.inl_desc _ _ _
  have hd₂ : A ◁ j₂ ≫ d = H₂ := po'.inr_desc _ _ _
  have sq : CommSq d (A ◁ (horn 2 k).ι) q (snd _ _ ≫ σ) := ⟨by
    apply po'.hom_ext
    · rw [reassoc_of% hd₁, h₁]
      simp
    · rw [reassoc_of% hd₂, h₂]
      simp⟩
  have : HasLiftingProperty (A ◁ (horn 2 k).ι) q := by
    refine ((HigherToposTheory.isRightAnodyne_iff_rightAnodyneExtensions _).1
      (HigherToposTheory.IsRightAnodyne.whiskerLeft
        ((HigherToposTheory.isRightAnodyne_iff_rightAnodyneExtensions _).2 ?_) A)) _ hq
    exact fun _ _ _ h ↦ h _ (LeanFormalizations.Quasicategories.rightHornInclusions.intro k hk)
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, sq.fac_left, hd₁]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, sq.fac_left, hd₂]

private theorem whiskerLeft_δ_one : A ◁ stdSimplex.δ (1 : Fin 2) = fst _ _ ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₀_snd,
      stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]

private theorem whiskerLeft_δ_zero : A ◁ stdSimplex.δ (0 : Fin 2) = fst _ _ ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₁_snd,
      stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const]

/-- An end of a side of `A ⊗ Δ[2]` is one of its three vertices. -/
private theorem vertex_whiskerLeft_δ (i : Fin 2) (j k : Fin 3)
    (h : (SimplexCategory.δ j).toOrderHom i = k) :
    lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm i)) ≫ A ◁ stdSimplex.δ j =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm k)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
      SSet.const_comp]
    congr 1
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply, ← h]
    rfl

private theorem vertex_whiskerLeft_δ_eq (i i' : Fin 2) (j j' : Fin 3)
    (h : (SimplexCategory.δ j).toOrderHom i = (SimplexCategory.δ j').toOrderHom i') :
    lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm i)) ≫ A ◁ stdSimplex.δ j =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm i')) ≫ A ◁ stdSimplex.δ j' :=
  (vertex_whiskerLeft_δ i j _ h).trans (vertex_whiskerLeft_δ i' j' _ rfl).symm

namespace IsTransport

/-- Transports compose. -/
theorem comp (hq : rightFibrations q) {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (τ : Edge.CompStruct a b c) {f₀ f₁ f₂ : A ⟶ E} (h₁ : IsTransport q a f₀ f₁)
    (h₂ : IsTransport q b f₁ f₂) : IsTransport q c f₀ f₂ := by
  obtain ⟨H, h0, h1, hp⟩ := h₁
  obtain ⟨H', h0', h1', hp'⟩ := h₂
  obtain ⟨K, k1, k2, kp⟩ := exists_extension_horn hq (k := 1) (by decide) horn₂₁.isPushout.{u}
    (H₁ := H) (H₂ := H')
    (by rw [whiskerLeft_δ_zero, whiskerLeft_δ_one, Category.assoc, Category.assoc, h1, h0'])
    (SSet.yonedaEquiv.symm τ.simplex)
    (by rw [horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂, hp])
    (by rw [horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀, hp'])
  rw [horn.ι_ι] at k1 k2
  refine ⟨A ◁ stdSimplex.δ 1 ≫ K, ?_, ?_, ?_⟩
  · rw [← h0, ← k1, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ K) (vertex_whiskerLeft_δ_eq 0 0 1 2 rfl)
  · rw [← h1', ← k2, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ K) (vertex_whiskerLeft_δ_eq 1 1 1 0 rfl)
  · rw [Category.assoc, kp, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁]

/-- Transports of one family along two sides of a triangle are related by a transport along the
third side. -/
theorem cancel (hq : rightFibrations q) {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (τ : Edge.CompStruct a b c) {f₀ f₁ f₂ : A ⟶ E} (h₁ : IsTransport q b f₁ f₂)
    (h₂ : IsTransport q c f₀ f₂) : IsTransport q a f₀ f₁ := by
  obtain ⟨H, h0, h1, hp⟩ := h₁
  obtain ⟨H', h0', h1', hp'⟩ := h₂
  obtain ⟨K, k1, k2, kp⟩ := exists_extension_horn hq (k := 2) (by decide) horn₂₂.isPushout.{u}
    (H₁ := H') (H₂ := H)
    (by rw [whiskerLeft_δ_zero, Category.assoc, Category.assoc, h1, h1'])
    (SSet.yonedaEquiv.symm τ.simplex)
    (by rw [horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁, hp'])
    (by rw [horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀, hp])
  rw [horn.ι_ι] at k1 k2
  refine ⟨A ◁ stdSimplex.δ 2 ≫ K, ?_, ?_, ?_⟩
  · rw [← h0', ← k1, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ K) (vertex_whiskerLeft_δ_eq 0 0 2 1 rfl)
  · rw [← h0, ← k2, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ K) (vertex_whiskerLeft_δ_eq 1 0 2 0 rfl)
  · rw [Category.assoc, kp, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂]

/-- A transport can be reindexed along a map of parameters. -/
theorem precomp {g : Edge x y} {f' f : A ⟶ E} (h : IsTransport q g f' f) (k : B ⟶ A) :
    IsTransport q g (k ≫ f') (k ≫ f) := by
  obtain ⟨H, h0, h1, hp⟩ := h
  refine ⟨k ▷ _ ≫ H, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, h0]
  · rw [ι₁_comp_assoc, h1]
  · rw [Category.assoc, hp, CartesianMonoidalCategory.whiskerRight_snd_assoc]

end IsTransport

/-- The homotopy of a transport along a degenerate edge lies over a vertex. -/
theorem isTransport_id_iff {f' f : A ⟶ E} :
    IsTransport q (Edge.id x) f' f ↔
      ∃ H : A ⊗ Δ[1] ⟶ E, ι₀ ≫ H = f' ∧ ι₁ ≫ H = f ∧ H ≫ q = SSet.const x := by
  simp only [IsTransport, HigherToposTheory.yonedaEquiv_symm_id_edge, SSet.comp_const]

/-- A family over the target of `g` has a transport along `g`. -/
theorem exists_isTransport (hq : rightFibrations q) (g : Edge x y) {f : A ⟶ E}
    (hf : f ≫ q = SSet.const y) : ∃ f' : A ⟶ E, IsTransport q g f' f ∧ f' ≫ q = SSet.const x := by
  have h0 : (ι₀ : A ⟶ _) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm g.edge = SSet.const x := by
    rw [← Category.assoc, ι₀_snd, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from A),
      ← stdSimplex.δ_one_eq_const, Category.assoc, g.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have h1 : (ι₁ : A ⟶ _) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm g.edge = SSet.const y := by
    rw [← Category.assoc, ι₁_snd, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from A),
      ← stdSimplex.δ_zero_eq_const, Category.assoc, g.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have sq : CommSq f ι₁ q (snd _ _ ≫ SSet.yonedaEquiv.symm g.edge) := ⟨hf.trans h1.symm⟩
  have : HasLiftingProperty (ι₁ : A ⟶ _) q :=
    LeanFormalizations.Quasicategories.rightAnodyneExtensions_terminalCylinderEndpoint A _ hq
  exact ⟨ι₀ ≫ sq.lift, ⟨sq.lift, rfl, sq.fac_left, sq.fac_right⟩, by
    rw [Category.assoc, sq.fac_right, h0]⟩

end HigherAlgebra.Quasicategory
