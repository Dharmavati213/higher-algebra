module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.2.1.11 (p. 40). Let `C` be a stable quasicategory with a
t-structure. The heart is the full subcategory of `C` on the objects that lie in `C≥0` and in `C≤0`.
The functor `π₀` from `C` to the heart is `τ≤0 ∘ τ≥0`, or equivalently `τ≥0 ∘ τ≤0`, and `πₙ` is `π₀`
after the shift `X ↦ X[-n]`.

`Pi₀ π` and `Pi₀' π` say that `π` is the first or the second composite, for some choice of the
truncation functors of 1.2.1.7. `Pi n π` says that `π` is `shiftBy s t (-n)` followed by a functor
with `Pi₀`. Here `shiftBy s t n` is the shift functor of 1.1.2.7. It is the power `n` of the
suspension functor of `s` for `0 ≤ n`, and the power `-n` of the loop functor of `t` otherwise.

The clauses say that the definition makes sense.
1. The heart is the intersection of the subcomplexes `C≥0` and `C≤0`.
2. Both composites take values in the heart, for all choices of the truncation functors.
3. The functor `π₀` exists, and the two composites are homotopic, that is, equivalent as functors.
   They may be formed with different choices. If the choices agree, the map `θ` of 1.2.1.10 for
   `m = n = 0` is such an equivalence. The clause itself only says that an equivalence exists.
4. The functor `πₙ` exists and does not depend on the choices, up to homotopy.

The other clauses are additions that check the definition. The functor `π₀` is an instance of `πₙ`
for `n = 0`, and on the heart it is homotopic to the identity. The object `πₙ x` is zero if `x` lies
in `C≥m` for some `m > n` or in `C≤m` for some `m < n`. This fixes the direction of the shift.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`,
written directly on `C`, and `shift P n`, `shift Q n` are `C≥n`, `C≤n`. These are the conditions of
1.2.1.4, where they are compared with t-structures on the triangulated category `hC`. `Stable` lists
the conditions of 1.1.1.9. -/
@[expose] public def HASpec.heart : Prop :=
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
  let Squares (C : SSet.{u}) : SSet.{u} := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
  let square {C : SSet.{u}} (S : (Squares C) _⦋0⦌) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    (SSet.functionSpaceVertexEquiv _ C).symm S
  let SuspensionSection {C : SSet.{u}} (s : C ⟶ Squares C) : Prop :=
    s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, IsZero C (vertex (square (s.app _ x)) 1 0) ∧
        CofiberSequence (square (s.app _ x))
  let LoopSection {C : SSet.{u}} (t : C ⟶ Squares C) : Prop :=
    t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, IsZero C (vertex (square (t.app _ x)) 1 0) ∧
        FiberSequence (square (t.app _ x))
  let power {C : SSet.{u}} (F : C ⟶ C) (n : ℕ) : C ⟶ C := (fun G ↦ G ≫ F)^[n] (𝟙 C)
  let shiftBy {C : SSet.{u}} (s t : C ⟶ Squares C) (n : ℤ) : C ⟶ C :=
    if 0 ≤ n then power (s ≫ evalAtVertex (squareShapeVertex 1 1) C) n.toNat
    else power (t ≫ evalAtVertex (squareShapeVertex 0 0) C) (-n).toNat
  ∀ (C : SSet.{u}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q →
    let below (n : ℤ) : C.Subcomplex := fullSubcategory C (shift Q n)
    let above (n : ℤ) : C.Subcomplex := fullSubcategory C (shift P n)
    let heart : C.Subcomplex := fullSubcategory C (P ⊓ Q)
    let Pi₀ (π : C ⟶ heart) : Prop :=
      ∃ (τle : C ⟶ below 0) (τge : C ⟶ above 0), IsQuasicategoryLeftAdjoint τle (below 0).ι ∧
        IsQuasicategoryLeftAdjoint (above 0).ι τge ∧
          π ≫ heart.ι = (τge ≫ (above 0).ι) ≫ τle ≫ (below 0).ι
    let Pi₀' (π : C ⟶ heart) : Prop :=
      ∃ (τle : C ⟶ below 0) (τge : C ⟶ above 0), IsQuasicategoryLeftAdjoint τle (below 0).ι ∧
        IsQuasicategoryLeftAdjoint (above 0).ι τge ∧
          π ≫ heart.ι = (τle ≫ (below 0).ι) ≫ τge ≫ (above 0).ι
    let Pi (n : ℤ) (π : C ⟶ heart) : Prop :=
      ∃ (s t : C ⟶ Squares C) (π₀ : C ⟶ heart), SuspensionSection s ∧ LoopSection t ∧ Pi₀ π₀ ∧
        π = shiftBy s t (-n) ≫ π₀
    heart = above 0 ⊓ below 0 ∧
    (∀ (τle : C ⟶ below 0) (τge : C ⟶ above 0), IsQuasicategoryLeftAdjoint τle (below 0).ι →
      IsQuasicategoryLeftAdjoint (above 0).ι τge →
        (∃! π : C ⟶ heart, π ≫ heart.ι = (τge ≫ (above 0).ι) ≫ τle ≫ (below 0).ι) ∧
        ∃! π : C ⟶ heart, π ≫ heart.ι = (τle ≫ (below 0).ι) ≫ τge ≫ (above 0).ι) ∧
    (∃ π, Pi₀ π) ∧ (∀ π π', Pi₀ π → Pi₀' π' → AreHomotopic π π') ∧
    (∀ π, Pi₀ π → Pi 0 π ∧ AreHomotopic (heart.ι ≫ π) (𝟙 (heart : SSet.{u}))) ∧
    ∀ n : ℤ, (∃ π, Pi n π) ∧ (∀ π π', Pi n π → Pi n π' → AreHomotopic π π') ∧
      ∀ π, Pi n π → ∀ x : C _⦋0⦌,
        (∀ m : ℤ, n < m → x ∈ (above m).obj (op ⦋0⦌) →
          IsZero C ((π ≫ heart.ι).app (op ⦋0⦌) x)) ∧
        ∀ m : ℤ, m < n → x ∈ (below m).obj (op ⦋0⦌) →
          IsZero C ((π ≫ heart.ι).app (op ⦋0⦌) x)
