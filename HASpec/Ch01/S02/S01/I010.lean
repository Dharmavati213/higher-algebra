module

public import HigherToposTheory.Chapter5.AdjunctionUnitExchange
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.2.1.10 (p. 39), with the text before it. Let `C` be a stable
quasicategory with a t-structure, and let `m` and `n` be integers. The subcomplexes `below`, `above`
and `both` are `C≤m`, `C≥n` and `C≤m ∩ C≥n`. The functors `τle` and `τge` are any choice of `τ≤m`
and `τ≥n` of 1.2.1.7. The maps `i` and `j` are the inclusions of `both` in `below` and `above`.

1. The printed square commutes. There is one functor `τle'` from `C≥n` to `C≤m ∩ C≥n` which agrees
   with `τ≤m` after the inclusions. This contains the claim that `τ≤m` maps `C≥n` to itself.
2. The functor `τ≥n` restricts to a functor from `C≤m` to `C≤m ∩ C≥n`, and the restriction is a
   right adjoint of `i`. So the source can write `τ≥n` for the right adjoint of `i`.
3. The transformation `θ` from `τ≤m ∘ τ≥n` to `τ≥n ∘ τ≤m` is an equivalence of functors from `C` to
   `C≤m ∩ C≥n`.

The source takes `θ` from HTT, Section 7.3.1. It is the transformation that the square induces on
the right adjoints of its horizontal maps. Here `τge'` is any right adjoint of `i`, and `η` and `η'`
are any units of the two adjunctions, with counits `hη.counit : above.ι τ≥n ⟶ 𝟙` and
`hη'.counit : i τge' ⟶ 𝟙`. Transformations are taken in the homotopy categories of the functor
quasicategories, where an equivalence is an isomorphism. The map `θ` is the only one for which
`i θ` followed by the second counit at `τ≤m` is `τ≤m` applied to the first counit. This is the
usual description of the induced map by adjunction. The statement says that exactly one `θ` has this
property and that it is an isomorphism.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`,
written directly on `C`, and `shift P n`, `shift Q n` are `C≥n`, `C≤n`. These are the conditions of
1.2.1.4, where they are compared with t-structures on the triangulated category `hC`. `Stable` lists
the conditions of 1.1.1.9. -/
@[expose] public def HASpec.truncationsCommute : Prop :=
  let vertex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{u}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {C : SSet.{u}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X ↦
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
      P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
  let IsTStructure {C : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (SSet.HomotopyCategory.mk (vertex σ 0 0)) ∧
      shift Q (-1) (SSet.HomotopyCategory.mk (vertex σ 1 1))
  ∀ (C : SSet.{u}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q → ∀ m n : ℤ,
      let below : C.Subcomplex := fullSubcategory C (shift Q m)
      let above : C.Subcomplex := fullSubcategory C (shift P n)
      let both : C.Subcomplex := fullSubcategory C (shift P n ⊓ shift Q m)
      ∀ (τle : C ⟶ below) (τge : C ⟶ above) (i : (both : SSet.{u}) ⟶ below)
        (j : (both : SSet.{u}) ⟶ above),
        IsQuasicategoryLeftAdjoint τle below.ι → IsQuasicategoryLeftAdjoint above.ι τge →
        i ≫ below.ι = both.ι → j ≫ above.ι = both.ι →
        (∃! τle' : (above : SSet.{u}) ⟶ both, τle' ≫ i = above.ι ≫ τle) ∧
        (∃ τge' : (below : SSet.{u}) ⟶ both, τge' ≫ j = below.ι ≫ τge ∧
          IsQuasicategoryLeftAdjoint i τge') ∧
        ∀ (τle' : (above : SSet.{u}) ⟶ both) (τge' : (below : SSet.{u}) ⟶ both)
          (h : τle' ≫ i = above.ι ≫ τle)
          (η : AdjunctionUnitTransformation above.ι τge) (hη : η.IsUnit)
          (η' : AdjunctionUnitTransformation i τge') (hη' : η'.IsUnit),
          ∃ θ : functorHomotopyObj (τge ≫ τle') ≅ functorHomotopyObj (τle ≫ τge'),
            ∀ θ' : functorHomotopyObj (τge ≫ τle') ⟶ functorHomotopyObj (τle ≫ τge'),
              natTransWhiskerRight i rfl (Category.assoc τle τge' i) θ' ≫
                  natTransWhiskerLeft τle rfl (Category.comp_id τle) hη'.counit =
                natTransWhiskerRight τle
                  (show (τge ≫ above.ι) ≫ τle = (τge ≫ τle') ≫ i by
                    rw [Category.assoc, Category.assoc, h])
                  (Category.id_comp τle) hη.counit ↔ θ' = θ.hom
