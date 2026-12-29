module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter5.HomotopyPullbackColimits
import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer

/-!
# Homotopy pullbacks of stable quasicategories

Let `P` be a homotopy pullback of stable quasicategories along exact functors. Finite limits and
colimits in `P` exist and are detected by the two projections, because the functors preserve them.
So `P` is stable, the two projections are exact, and a functor to `P` is exact exactly when its two
components are exact.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero IsInitial IsFinal IsPointed)
open HigherAlgebra.Pointed
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {P X Y Z : SSet.{u}} [P.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
  [Z.Quasicategory] {a : P ⟶ X} {b : P ⟶ Y} {F : X ⟶ Z} {G : Y ⟶ Z}

private theorem isInitial_iff (sq : IsJoyalHomotopyCartesian a b F G) (hX : IsStable X)
    (hY : IsStable Y) (hF : IsExact F) (hG : IsExact G) :
    (∀ v : P _⦋0⦌, IsInitial P v ↔
      IsInitial X (a.app (op ⦋0⦌) v) ∧ IsInitial Y (b.app (op ⦋0⦌) v)) ∧ ∃ v, IsInitial P v :=
  sq.initialObjects (hX.1.imp fun _ h => h.1) (hY.1.imp fun _ h => h.1)
    (fun _ hx => (hF.isZero_app (isZero_of_isInitial hX.1 hx)).1)
    (fun _ hx => (hG.isZero_app (isZero_of_isInitial hY.1 hx)).1)

private theorem isZero_iff_and_isPointed (sq : IsJoyalHomotopyCartesian a b F G) (hX : IsStable X)
    (hY : IsStable Y) (hZ : IsStable Z) (hF : IsExact F) (hG : IsExact G) :
    (∀ v : P _⦋0⦌, IsZero P v ↔
      IsZero X (a.app (op ⦋0⦌) v) ∧ IsZero Y (b.app (op ⦋0⦌) v)) ∧ IsPointed P := by
  have : P.op.Quasicategory := quasicategory_op
  have : X.op.Quasicategory := quasicategory_op
  have : Y.op.Quasicategory := quasicategory_op
  have : Z.op.Quasicategory := quasicategory_op
  obtain ⟨h₁, v, hv⟩ := isInitial_iff sq hX hY hF hG
  have h₂ := (isInitial_iff sq.op (isStable_op_iff.2 hX) (isStable_op_iff.2 hY)
    ((isExact_op_iff hX hZ).2 hF) ((isExact_op_iff hY hZ).2 hG)).1
  have key (v : P _⦋0⦌) : IsZero P v ↔
      IsZero X (a.app (op ⦋0⦌) v) ∧ IsZero Y (b.app (op ⦋0⦌) v) := by
    have h₂' : IsFinal P v ↔ IsFinal X (a.app (op ⦋0⦌) v) ∧ IsFinal Y (b.app (op ⦋0⦌) v) := by
      rw [isFinal_iff_isInitial_op, isFinal_iff_isInitial_op, isFinal_iff_isInitial_op]
      exact h₂ _
    rw [IsZero, h₁, h₂']
    exact and_and_and_comm
  exact ⟨key, v, (key v).2 ⟨isZero_of_isInitial hX.1 ((h₁ v).1 hv).1,
    isZero_of_isInitial hY.1 ((h₁ v).1 hv).2⟩⟩

private theorem limits (sq : IsJoyalHomotopyCartesian a b F G) (hX : IsStable X)
    (hY : IsStable Y) (hZ : IsStable Z) (hF : IsExact F) (hG : IsExact G) :
    (∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ P,
      IsPullbackSquare σ ↔ IsPullbackSquare (σ ≫ a) ∧ IsPullbackSquare (σ ≫ b)) ∧
        AdmitsPullbacks P := by
  obtain ⟨h₁, h₂⟩ := sq.limits (Λ[2, 2] : SSet.{u}) hX.admitsPullbacks hY.admitsPullbacks
    ((preservesFiniteLimits_iff_isExact hX hZ).2 hF _)
    ((preservesFiniteLimits_iff_isExact hY hZ).2 hG _)
  exact ⟨fun σ => h₁ (horn22LeftConeIsoSquare.hom ≫ σ), h₂⟩

private theorem colimits (sq : IsJoyalHomotopyCartesian a b F G) (hX : IsStable X)
    (hY : IsStable Y) (hZ : IsStable Z) (hF : IsExact F) (hG : IsExact G) :
    (∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ P,
      IsPushoutSquare σ ↔ IsPushoutSquare (σ ≫ a) ∧ IsPushoutSquare (σ ≫ b)) ∧
        AdmitsPushouts P := by
  obtain ⟨h₁, h₂⟩ := sq.colimits (Λ[2, 0] : SSet.{u}) (hX.admitsFiniteColimits (Λ[2, 0] : SSet.{u}))
    (hY.admitsFiniteColimits (Λ[2, 0] : SSet.{u}))
    ((preservesFiniteColimits_iff_isExact hX hZ).2 hF (Λ[2, 0] : SSet.{u}))
    ((preservesFiniteColimits_iff_isExact hY hZ).2 hG (Λ[2, 0] : SSet.{u}))
  exact ⟨fun σ => h₁ (horn20RightConeIsoSquare.hom ≫ σ), h₂⟩

/-- A homotopy pullback of stable quasicategories along exact functors is stable. -/
theorem isStable_of_isJoyalHomotopyPullback {sq : CommSq a b F G}
    (h : IsJoyalHomotopyPullback sq) (hX : IsStable X) (hY : IsStable Y) (hZ : IsStable Z)
    (hF : IsExact F) (hG : IsExact G) : IsStable P := by
  replace h := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).2 h
  obtain ⟨h₁, h₂⟩ := limits h hX hY hZ hF hG
  obtain ⟨h₃, h₄⟩ := colimits h hX hY hZ hF hG
  refine isStable_iff_admitsPullbacks_and_admitsPushouts.2
    ⟨(isZero_iff_and_isPointed h hX hY hZ hF hG).2, h₂, h₄, fun σ => ?_⟩
  rw [h₁, h₃, hX.isPushoutSquare_iff_isPullbackSquare, hY.isPushoutSquare_iff_isPullbackSquare]

/-- A functor to a homotopy pullback of stable quasicategories along exact functors is exact
exactly when its two components are exact. -/
theorem isExact_iff_of_isJoyalHomotopyPullback {sq : CommSq a b F G}
    (h : IsJoyalHomotopyPullback sq) (hX : IsStable X) (hY : IsStable Y) (hZ : IsStable Z)
    (hF : IsExact F) (hG : IsExact G) {E : SSet.{u}} (H : E ⟶ P) :
    IsExact H ↔ IsExact (H ≫ a) ∧ IsExact (H ≫ b) := by
  replace h := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).2 h
  have hz := (isZero_iff_and_isPointed h hX hY hZ hF hG).1
  have hf (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ P) :
      IsFiberSequence σ ↔ IsFiberSequence (σ ≫ a) ∧ IsFiberSequence (σ ≫ b) := by
    rw [IsFiberSequence, hz, (limits h hX hY hZ hF hG).1]
    exact and_and_and_comm
  simp only [IsExact, hz, hf, Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply,
    forall_and]
  exact and_and_and_comm

/-- The first projection of a homotopy pullback of stable quasicategories along exact functors is
exact. -/
theorem isExact_fst_of_isJoyalHomotopyPullback {sq : CommSq a b F G}
    (h : IsJoyalHomotopyPullback sq) (hX : IsStable X) (hY : IsStable Y) (hZ : IsStable Z)
    (hF : IsExact F) (hG : IsExact G) : IsExact a := by
  simpa using ((isExact_iff_of_isJoyalHomotopyPullback h hX hY hZ hF hG (𝟙 P)).1 (.id P)).1

/-- The second projection of a homotopy pullback of stable quasicategories along exact functors is
exact. -/
theorem isExact_snd_of_isJoyalHomotopyPullback {sq : CommSq a b F G}
    (h : IsJoyalHomotopyPullback sq) (hX : IsStable X) (hY : IsStable Y) (hZ : IsStable Z)
    (hF : IsExact F) (hG : IsExact G) : IsExact b := by
  simpa using ((isExact_iff_of_isJoyalHomotopyPullback h hX hY hZ hF hG (𝟙 P)).1 (.id P)).2

end HigherAlgebra.Stable
