module

public import HigherAlgebra.Limits.EndofunctorTower
public import HigherAlgebra.Pointed.LoopFunctor
public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter7.PointedObjects
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.Excision.PointedTarget
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Spectra.ExcisiveUniversal
import HigherAlgebra.Spectra.LoopTowerStability
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.LoopTowerEvaluation
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.ProductFiniteLimits

/-!
# Spectrum objects and the loop tower

Let `D` be a pointed quasicategory with finite limits, and let `Ω` be a loop functor on `D`.
The homotopy limit `T` of the tower `⋯ ⟶ D ⟶ D` with all maps equal to `Ω` is stable. Left exact
functors from a stable source to `T` agree with left exact functors to `D`, by projection to any
level of the tower. The quasicategory `Sp(D)` has the same property for the evaluation `Ω∞`. So
there is an equivalence `Sp(D) ⟶ T`, and its projection to a chosen level is `Ω∞`.

If `C` has finite limits, but is not necessarily pointed, then `Sp(C)` is equivalent to the
spectrum objects of the pointed objects `C∗`. This gives an equivalence of `Sp(C)` with the
homotopy limit of the loop tower on `C∗`, as in Higher Algebra, Remark 1.4.2.25.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces
open HigherAlgebra.Limits.EndofunctorTower (tower level)
open HigherAlgebra.Pointed HigherAlgebra.Stable
open HigherToposTheory.LeftExactInfinityCategories
  (AdmitsFiniteLimits admitsFiniteLimits_iff_exists_isLimitDiagram)
open LeanFormalizations.Quasicategories (IsPointed IsFinal)
open SSet.HomotopyCategory (objEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

private theorem leftExact_eq_reducedExcisiveFunctors {S X : SSet.{u}} [S.Quasicategory]
    [X.Quasicategory] (hS : IsStable S) :
    fullSubcategory ((ihom S).obj X) (fun x =>
      IsLeftExact ((functionSpaceVertexEquiv S X).symm (objEquiv x))) =
      reducedExcisiveFunctors S X := by
  ext m σ
  exact (forall_congr' fun v =>
    ((reduced_excisive_iff_preservesFiniteLimits hS).trans
      (preservesFiniteLimits_iff_isLeftExact hS)).symm.trans and_comm).trans forall_and

/-- For a pointed quasicategory `D` with finite limits and a loop functor on `D`, there is an
equivalence from `Sp(D)` to the homotopy limit of the loop tower. The equivalence can be chosen
such that the projection to the level `n` is the evaluation `Ω∞`. -/
theorem exists_categoricalEquivalence_spectrumObjects_loopTower {D : SSet.{u + 1}}
    [D.Quasicategory] (hD : IsPointed D) (hlim : AdmitsFiniteLimits D)
    {t : D ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj D} (ht : IsLoopSection t)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) (n : ℕ) :
    ∃ e : (spectrumObjects D : SSet.{u + 1}) ⟶ tower (loopFunctor t),
      SimplicialMap.IsCategoricalEquivalence e ∧
        e ≫ level (loopFunctor t) n = omegaInfinity D z := by
  have lim := (admitsFiniteLimits_iff_exists_isLimitDiagram D).mp hlim
  have hp : AdmitsPullbacks D := fun p => lim _ p
  have hf : ∃ x, IsFinal D x := hD.imp fun _ h => h.2
  let : (spectrumObjects D : SSet.{u + 1}).Quasicategory := quasicategory_spectrumObjects D
  refine exists_categoricalEquivalence_loopTower_over (isStable_spectrumObjects hf hp) hD lim ht
    (isStable_loopTower hD hlim ht) (omegaInfinity D z) (fun S _ hS => ?_) n
  intro L
  have hL (X : SSet.{u + 1}) [X.Quasicategory] : L X = reducedExcisiveFunctors S X :=
    leftExact_eq_reducedExcisiveFunctors hS
  rw [hL, hL]
  exact exists_categoricalEquivalence_reducedExcisive_spectrumObjects hS.1
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts S).mp
      hS.admitsFiniteColimits).2 hf hp z.2

private theorem admitsFiniteLimits_pointedObjects {C : SSet.{u}} [C.Quasicategory]
    (hf : ∃ x, IsFinal C x) (hp : AdmitsPullbacks C) :
    AdmitsFiniteLimits (pointedObjects C : SSet.{u}) := by
  have : (pointedObjects C : SSet.{u}).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨z, hz⟩ := exists_isZeroObject_pointedObjects hf
  refine (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).mpr
    ⟨⟨_, ((isZero_op_iff z).mpr hz).1⟩, admitsPushouts_op_of_admitsPullbacks fun p => ?_⟩
  obtain ⟨q, hq, hl, -⟩ := exists_isLimitDiagram_pointedObjects hp p
  exact ⟨q, hq, hl⟩

/-- Let `C` be a quasicategory with finite limits. There is a functorial choice of loop squares
in the pointed objects `C∗`. For each such choice there is an equivalence from `Sp(C)` to the
homotopy limit of the loop tower on `C∗`. The projection to the level zero and the functor that
forgets the points give the evaluation `Ω∞` on `Sp(C)`. -/
theorem spectrumObjects_pointedLoopTower {C : SSet.{u + 1}} [C.Quasicategory]
    (hlim : AdmitsFiniteLimits C)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    let D : SSet.{u + 1} := pointedObjects C
    (∃ t : D ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj D, IsLoopSection t) ∧
      ∀ t : D ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj D, IsLoopSection t →
        ∃ e : (spectrumObjects C : SSet.{u + 1}) ⟶ tower (loopFunctor t),
          SimplicialMap.IsCategoricalEquivalence e ∧
            e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget C = omegaInfinity C z := by
  intro D
  have hf : ∃ x, IsFinal C x := exists_isFinal_of_admitsFiniteColimits_op hlim
  have hp : AdmitsPullbacks C := fun p =>
    (admitsFiniteLimits_iff_exists_isLimitDiagram C).mp hlim (Λ[2, 2] : SSet.{u + 1}) p
  have hD : IsPointed D := exists_isZeroObject_pointedObjects hf
  have hDl : AdmitsFiniteLimits D := admitsFiniteLimits_pointedObjects hf hp
  have hDp : AdmitsPullbacks D := fun p =>
    (admitsFiniteLimits_iff_exists_isLimitDiagram D).mp hDl (Λ[2, 2] : SSet.{u + 1}) p
  refine ⟨exists_isLoopSection hD (hasFiber_of_admitsPullbacks hD hDp), fun t ht => ?_⟩
  have : (pointedFiniteSpaces.{u} : SSet.{u + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  obtain ⟨f, hf_comp, hf_triv⟩ : ∃ f : (spectrumObjects D : SSet.{u + 1}) ⟶
      (spectrumObjects C : SSet.{u + 1}), f ≫ (spectrumObjects C).ι =
        (spectrumObjects D).ι ≫ (ihom _).map (pointedObjectsTarget C) ∧ trivialKanFibrations f :=
    exists_trivialKanFibration_reducedExcisiveFunctors isPointed_pointedFiniteSpaces hf hp
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hf_triv
  have hf_eq : SimplicialMap.IsCategoricalEquivalence f :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f
      (categoricalEquivalence_of_rlp_monomorphisms (by
        rwa [← trivialKanFibrations_eq_rlp_monomorphisms]))
  have hs_eq : SimplicialMap.IsCategoricalEquivalence s :=
    SimplicialMap.IsCategoricalEquivalence.of_postcomp hf_eq (by
      rw [hs]; exact SimplicialMap.IsCategoricalEquivalence.id _)
  obtain ⟨e, he, hz⟩ :=
    exists_categoricalEquivalence_spectrumObjects_loopTower hD hDl ht z 0
  refine ⟨s ≫ e, hs_eq.comp he, ?_⟩
  have hΩ : omegaInfinity D z ≫ pointedObjectsTarget C = f ≫ omegaInfinity C z := by
    dsimp only [omegaInfinity]
    rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, ← hf_comp, Category.assoc]
  calc (s ≫ e) ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget C
      = s ≫ (e ≫ level (loopFunctor t) 0) ≫ pointedObjectsTarget C := by simp only [Category.assoc]
    _ = (s ≫ f) ≫ omegaInfinity C z := by rw [hz, hΩ, Category.assoc]
    _ = omegaInfinity C z := by rw [hs, Category.id_comp]

end HigherAlgebra.Spectra
