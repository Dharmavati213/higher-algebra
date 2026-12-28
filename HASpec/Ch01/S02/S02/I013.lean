module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Abelian.Basic

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open SSet.HomotopyCategory (mk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v w

/-- Higher Algebra, Remark 1.2.2.13 (p. 52). Let `C` be a stable quasicategory with a t-structure,
whose heart is equivalent to the nerve of an abelian category `A`, and let `C` admit sequential
colimits.

The following claims do not use compatibility.

1. `C≥0` admits sequential colimits, and its inclusion in `C` preserves them. The second part is an
   addition.
2. The nerve of `A` is a localization of `C≥0`. The functor from `nerve A` to `C≥0` is fully
   faithful, and it has a left adjoint, which is `π₀` restricted to `C≥0`.
3. The nerve of `A` admits sequential colimits. Equivalently `A` has colimits of functors from `ℕ`.

The following claims hold if the t-structure is compatible with sequential colimits.

4. The inclusion of the nerve of `A` in `C` preserves sequential colimits.
5. For every integer `n` the functor `π n` from `C` to the nerve of `A` preserves them.
6. Sequential colimits in `A` are exact. The clause says that the colimit functor preserves finite
   limits. As a left adjoint it preserves all colimits.
7. The printed second form of 6. If a map of sequences in `A` is a monomorphism at every stage,
   then the induced map of colimits is a monomorphism.

`Admits` and `Compatible` are the conditions of 1.2.2.12, and `Preserves f` says that `f` sends
colimit diagrams on `ω` to colimit diagrams. The equivalence `e` identifies the heart with the
nerve of `A`, and `j` is any inverse of `e` up to homotopy. `Pi n` describes the functors `π n` of
1.2.1.11, as `π₀` after an `n`-fold loop functor, or a suspension functor if `n` is negative.
`Stable`, `IsTStructure`, `Pi₀`, `SuspensionSection`, `LoopSection` and `shiftBy` are those of
1.2.1.11 and 1.2.1.12. -/
@[expose] public def HASpec.sequentialColimitsExact : Prop :=
  let vertex {C : SSet.{max w v}} (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{max w v}} (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{max w v}} (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{max w v}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {C : SSet.{max w v}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {C : SSet.{max w v}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X ↦
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧ P (mk (s 0)) ∧ mk (s n) = X
  let IsTStructure {C : SSet.{max w v}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (mk (vertex σ 0 0)) ∧ shift Q (-1) (mk (vertex σ 1 1))
  let Squares (C : SSet.{max w v}) : SSet.{max w v} :=
    (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C
  let square {C : SSet.{max w v}} (S : (Squares C) _⦋0⦌) : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C :=
    (SSet.functionSpaceVertexEquiv _ C).symm S
  let SuspensionSection {C : SSet.{max w v}} (s : C ⟶ Squares C) : Prop :=
    s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, IsZero C (vertex (square (s.app _ x)) 1 0) ∧
        CofiberSequence (square (s.app _ x))
  let LoopSection {C : SSet.{max w v}} (t : C ⟶ Squares C) : Prop :=
    t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, IsZero C (vertex (square (t.app _ x)) 1 0) ∧
        FiberSequence (square (t.app _ x))
  let power {C : SSet.{max w v}} (F : C ⟶ C) (n : ℕ) : C ⟶ C := (fun G ↦ G ≫ F)^[n] (𝟙 C)
  let shiftBy {C : SSet.{max w v}} (s t : C ⟶ Squares C) (n : ℤ) : C ⟶ C :=
    if 0 ≤ n then power (s ≫ evalAtVertex (squareShapeVertex 1 1) C) n.toNat
    else power (t ≫ evalAtVertex (squareShapeVertex 0 0) C) (-n).toNat
  let ω : SSet.{max w v} := nerve (ULift.{max w v} ℕ)
  let Admits (D : SSet.{max w v}) : Prop := ∀ p : ω ⟶ D, ∃ q : simplicialRightCone ω ⟶ D,
    simplicialRightConeDiagram.app ω ≫ q = p ∧ IsColimitDiagram q
  let Preserves {D D' : SSet.{max w v}} (f : D ⟶ D') : Prop :=
    ∀ q : simplicialRightCone ω ⟶ D, IsColimitDiagram q → IsColimitDiagram (q ≫ f)
  let Compatible {C : SSet.{max w v}} (Q : ObjectProperty C.HomotopyCategory) : Prop :=
    ∀ q : simplicialRightCone ω ⟶ C, IsColimitDiagram q →
      (∀ k : ω _⦋0⦌, Q (mk ((simplicialRightConeDiagram.app ω ≫ q).app _ k))) →
        Q (mk (colimitConeApex q))
  ∀ (C : SSet.{max w v}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q → Admits C →
    let below : C.Subcomplex := fullSubcategory C (shift Q 0)
    let above : C.Subcomplex := fullSubcategory C (shift P 0)
    let heart : C.Subcomplex := fullSubcategory C (P ⊓ Q)
    let Pi₀ (π : C ⟶ heart) : Prop :=
      ∃ (τle : C ⟶ below) (τge : C ⟶ above), IsQuasicategoryLeftAdjoint τle below.ι ∧
        IsQuasicategoryLeftAdjoint above.ι τge ∧
          π ≫ heart.ι = (τge ≫ above.ι) ≫ τle ≫ below.ι
    let Pi (n : ℤ) (π : C ⟶ heart) : Prop :=
      ∃ (s t : C ⟶ Squares C) (π₀ : C ⟶ heart), SuspensionSection s ∧ LoopSection t ∧ Pi₀ π₀ ∧
        π = shiftBy s t (-n) ≫ π₀
    (Admits above ∧ Preserves above.ι) ∧
    ∀ (A : Type w) [Category.{v} A] [Abelian A] (e : (heart : SSet.{max w v}) ⟶ nerve A)
      (j : nerve A ⟶ heart), SSet.categoricalEquivalences e →
      AreHomotopic (e ≫ j) (𝟙 _) → AreHomotopic (j ≫ e) (𝟙 _) →
      (∀ inc : (heart : SSet.{max w v}) ⟶ above, inc ≫ above.ι = heart.ι →
        SimplicialMap.IsFullyFaithful (j ≫ inc) ∧
        ∀ π₀, Pi₀ π₀ → IsQuasicategoryLeftAdjoint (above.ι ≫ π₀ ≫ e) (j ≫ inc)) ∧
      Admits (nerve A) ∧ HasColimitsOfShape ℕ A ∧
      (Compatible Q → Preserves (j ≫ heart.ι) ∧
        (∀ n π, Pi n π → Preserves (π ≫ e)) ∧
        ∀ [HasColimitsOfShape ℕ A], PreservesFiniteLimits (colim : (ℕ ⥤ A) ⥤ A) ∧
          ∀ (F G : ℕ ⥤ A) (f : F ⟶ G), (∀ n, Mono (f.app n)) →
            ∀ (a : Cocone F) (b : Cocone G) (ha : IsColimit a), IsColimit b →
              Mono (ha.desc ((Cocone.precompose f).obj b)))
