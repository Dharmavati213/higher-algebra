module

public import HigherAlgebra.Pointed.LoopFunctor
public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter5.AmbientTowerHomotopyEqualizer
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter7.PointedObjects
public import Mathlib.CategoryTheory.Functor.OfSequence
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.Excision.PointedTarget
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Limits.TowerProjection
import HigherAlgebra.Pointed.LoopTower
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Spectra.Evaluation.Defs
import HigherAlgebra.Spectra.FiniteSpacesUniversal
import HigherAlgebra.Spectra.LoopTowerStability
import HigherAlgebra.Spectra.StableEvaluation
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.SheafKSheafEquivalence
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory

/-!
# Spectrum objects via the loop tower

We prove Higher Algebra, Proposition 1.4.2.24 (`exists_categoricalEquivalence_spectrumObjects_loopTower`)
and Remark 1.4.2.25 (`spectrumObjects_pointedLoopTower`):

1. For a pointed quasicategory `D` admitting finite limits and any loop section `t` on `D`
   with loop functor `Ω = loopFunctor t`, the quasicategory `Sp(D)` of spectrum objects in `D`
   is categorically equivalent to the homotopy limit `T` of the loop tower
   `⋯ → D → D` along `Ω`.
2. For any quasicategory `C` admitting finite limits, a loop section exists on `C∗ = pointedObjects C`,
   and for every loop section `t` on `C∗`, `Sp(C)` is categorically equivalent to the homotopy limit
   of the loop tower on `C∗`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Limits
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HigherToposTheory.CoefficientSheafIntersection
  (functorSwapIso functorSwapIso_hom_evalAtVertex)
open HigherToposTheory.LeftExactInfinityCategories
  (AdmitsFiniteLimits admitsFiniteLimits_iff_exists_isLimitDiagram)
open LeanFormalizations.Quasicategories (IsPointed IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

private abbrev Q := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]
private abbrev J := SSet.coherentIso.{u + 1}

/-- Evaluation at any two vertices of `SSet.coherentIso` are homotopic as functors
`Fun(J, X) ⟶ X`. -/
private theorem areHomotopic_evalAtVertex_coherentIso {X : SSet.{u + 1}} [X.Quasicategory]
    (j : J _⦋0⦌) :
    AreHomotopic (evalAtVertex SSet.coherentIso.x₀ X) (evalAtVertex j X) := by
  have : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  have htriv : trivialKanFibrations (evalAtVertex SSet.coherentIso.x₀ X) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact AssociatedRelativeOvercategory.coherentEvaluation_rlp X SSet.coherentIso.x₀
  let c : X ⟶ (ihom J).obj X := curry (snd J X)
  have hc_ev (v : J _⦋0⦌) : c ≫ evalAtVertex v X = 𝟙 X := by
    dsimp only [c]
    rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]
  have hhom : AreHomotopic (evalAtVertex SSet.coherentIso.x₀ X ≫ c) (𝟙 ((ihom J).obj X)) := by
    apply areHomotopic_of_comp_trivialKanFibration htriv
    rw [Category.assoc, hc_ev, Category.comp_id, Category.id_comp]
  have hpost := hhom.comp_right (evalAtVertex j X)
  rwa [Category.assoc, hc_ev, Category.comp_id, Category.id_comp] at hpost

/-- If a functor `g : J ⟶ Fun(A, D)` sends `x₀` into `reducedExcisiveFunctors A D`, then it sends
every vertex of `J` into `reducedExcisiveFunctors A D`. -/
private theorem mem_reducedExcisiveFunctors_of_coherentIso {A D : SSet.{u + 1}}
    [A.Quasicategory] [D.Quasicategory]
    (g : J ⟶ (ihom A).obj D)
    (hx₀ : g.app (op ⦋0⦌) SSet.coherentIso.x₀ ∈ (reducedExcisiveFunctors A D).obj (op ⦋0⦌))
    (j : J _⦋0⦌) :
    g.app (op ⦋0⦌) j ∈ (reducedExcisiveFunctors A D).obj (op ⦋0⦌) := by
  have : ((ihom A).obj D).Quasicategory := functorSimplicialSet_quasicategory A D
  let F₀ : A ⟶ D := (functionSpaceVertexEquiv A D).symm (g.app (op ⦋0⦌) SSet.coherentIso.x₀)
  let Fj : A ⟶ D := (functionSpaceVertexEquiv A D).symm (g.app (op ⦋0⦌) j)
  have hF₀_exc : IsExcisive F₀ := (mem_fullSubcategory_obj_zero _ _).mp hx₀.1
  have hF₀_red : IsReduced F₀ := (mem_fullSubcategory_obj_zero _ _).mp hx₀.2
  -- Show `AreHomotopic F₀ Fj` from `areHomotopic_evalAtVertex_coherentIso j`.
  have hhom : AreHomotopic F₀ Fj := by
    have hcomp := (areHomotopic_evalAtVertex_coherentIso (X := (ihom A).obj D) j).comp_left
      (SSet.const (X := (Δ[0] : SSet.{u + 1})) (functionSpaceVertexEquiv J ((ihom A).obj D) g))
    rw [SSet.const_comp, evalAtVertex_app_functionSpaceVertexEquiv,
      SSet.const_comp, evalAtVertex_app_functionSpaceVertexEquiv] at hcomp
    obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso _ _).mp hcomp
    have hiso : HomotopyCategory.mk (functionSpaceVertexEquiv A D F₀) ≅
        HomotopyCategory.mk (functionSpaceVertexEquiv A D Fj) := by
      let ev := evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ((ihom A).obj D)
      have hsrc : ev.app (op ⦋0⦌) (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 1}) ((ihom A).obj D)
          (SSet.const (g.app (op ⦋0⦌) SSet.coherentIso.x₀))) =
          functionSpaceVertexEquiv A D F₀ := by
        rw [evalAtVertex_app_functionSpaceVertexEquiv]
        exact (Equiv.apply_symm_apply _ _).symm
      have htgt : ev.app (op ⦋0⦌) (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 1}) ((ihom A).obj D)
          (SSet.const (g.app (op ⦋0⦌) j))) =
          functionSpaceVertexEquiv A D Fj := by
        rw [evalAtVertex_app_functionSpaceVertexEquiv]
        exact (Equiv.apply_symm_apply _ _).symm
      exact eqToIso (congrArg HomotopyCategory.mk hsrc.symm) ≪≫
        (mapHomotopyCategory ev).mapIso e ≪≫
        eqToIso (congrArg HomotopyCategory.mk htgt)
    exact (areHomotopic_iff_nonempty_iso F₀ Fj).mpr ⟨hiso⟩
  refine ⟨(mem_fullSubcategory_obj_zero _ _).mpr ?_, (mem_fullSubcategory_obj_zero _ _).mpr ?_⟩
  · intro σ hσ
    have hlim : IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ σ ≫ F₀) := hF₀_exc σ hσ
    have hhom' : AreHomotopic (horn22LeftConeIsoSquare.hom ≫ σ ≫ F₀)
        (horn22LeftConeIsoSquare.hom ≫ σ ≫ Fj) :=
      (hhom.comp_left σ).comp_left horn22LeftConeIsoSquare.hom
    exact (isLimitDiagram_iff_of_areHomotopic hhom').mp hlim
  · intro x hx
    have hfin : IsFinal D (F₀.app (op ⦋0⦌) x) := hF₀_red x hx
    obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso F₀ Fj).mp hhom
    have hiso : HomotopyCategory.mk (F₀.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (Fj.app (op ⦋0⦌) x) := by
      have hsrc : (evalAtVertex x D).app (op ⦋0⦌) (functionSpaceVertexEquiv A D F₀) =
          F₀.app (op ⦋0⦌) x := evalAtVertex_app_functionSpaceVertexEquiv F₀ x
      have htgt : (evalAtVertex x D).app (op ⦋0⦌) (functionSpaceVertexEquiv A D Fj) =
          Fj.app (op ⦋0⦌) x := evalAtVertex_app_functionSpaceVertexEquiv Fj x
      exact eqToIso (congrArg HomotopyCategory.mk hsrc.symm) ≪≫
        (mapHomotopyCategory (evalAtVertex x D)).mapIso e ≪≫
        eqToIso (congrArg HomotopyCategory.mk htgt)
    exact isFinal_of_nonempty_iso hfin ⟨hiso⟩

private theorem ofOpSequence_obj_eq {X : SSet.{u + 1}} (f : X ⟶ X) (n : ℕ) :
    (Functor.ofOpSequence (X := fun _ => X) (fun _ => f)).obj (op n) = X := rfl

private noncomputable def seqProdProj {X : SSet.{u + 1}} (f : X ⟶ X) (n : ℕ) :
    AmbientTower.towerProduct (Functor.ofOpSequence (X := fun _ => X) (fun _ => f)) ⟶ X :=
  Pi.π (fun m : ULift.{u + 1} ℕ =>
    (Functor.ofOpSequence (X := fun _ => X) (fun _ => f)).obj (op m.down)) ⟨n⟩ ≫
    eqToHom (ofOpSequence_obj_eq f n)

private noncomputable def seqProdLift {X K : SSet.{u + 1}} (f : X ⟶ X) (g : ℕ → (K ⟶ X)) :
    K ⟶ AmbientTower.towerProduct (Functor.ofOpSequence (X := fun _ => X) (fun _ => f)) :=
  Pi.lift fun m : ULift.{u + 1} ℕ => g m.down ≫ eqToHom (ofOpSequence_obj_eq f m.down).symm

private theorem seqProdLift_comp_proj {X K : SSet.{u + 1}} (f : X ⟶ X) (g : ℕ → (K ⟶ X)) (n : ℕ) :
    seqProdLift f g ≫ seqProdProj f n = g n := by
  dsimp only [seqProdLift, seqProdProj]
  rw [← Category.assoc, Pi.lift_comp_π, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem seqProd_hom_ext {X K : SSet.{u + 1}} (f : X ⟶ X)
    {g₁ g₂ : K ⟶ AmbientTower.towerProduct (Functor.ofOpSequence (X := fun _ => X) (fun _ => f))}
    (h : ∀ n, g₁ ≫ seqProdProj f n = g₂ ≫ seqProdProj f n) : g₁ = g₂ := by
  apply Pi.hom_ext
  rintro ⟨n⟩
  have hn := h n
  dsimp only [seqProdProj] at hn
  rw [← Category.assoc, ← Category.assoc] at hn
  exact (cancel_mono (eqToHom (ofOpSequence_obj_eq f n))).mp hn

private theorem seqShift_comp_proj {X : SSet.{u + 1}} (f : X ⟶ X) (n : ℕ) :
    AmbientTower.towerShift (Functor.ofOpSequence (X := fun _ => X) (fun _ => f)) ≫
      seqProdProj f n =
    seqProdProj f (n + 1) ≫ f := by
  let Y := Functor.ofOpSequence (X := fun _ => X) (fun _ => f)
  have hmap : Y.map (homOfLE (Nat.le_succ n)).op ≫ eqToHom (ofOpSequence_obj_eq f n) =
      eqToHom (ofOpSequence_obj_eq f (n + 1)) ≫ f := by
    have h : Y.map (homOfLE (Nat.le_succ n)).op = f :=
      Functor.ofOpSequence_map_homOfLE_succ (X := fun _ => X) (fun _ => f) n
    have h1 : Y.map (homOfLE (Nat.le_succ n)).op ≫ eqToHom (ofOpSequence_obj_eq f n) =
        Y.map (homOfLE (Nat.le_succ n)).op := Category.comp_id _
    have h2 : eqToHom (ofOpSequence_obj_eq f (n + 1)) ≫ f = f := Category.id_comp _
    exact h1.trans (h.trans h2.symm)
  dsimp only [AmbientTower.towerShift, seqProdProj]
  rw [← Category.assoc, Pi.lift_comp_π, Category.assoc, hmap, ← Category.assoc]

private noncomputable def seqTowerProj {X : SSet.{u + 1}} (f : X ⟶ X) (n : ℕ) :
    AmbientTower.towerHomotopyEqualizer (Functor.ofOpSequence (X := fun _ => X) (fun _ => f)) ⟶ X :=
  pullback.fst _ _ ≫ seqProdProj f n

private theorem seqTowerProj_eq_pi {X : SSet.{u + 1}} (f : X ⟶ X) (n : ℕ) :
    seqTowerProj f n =
      pullback.fst (AmbientTower.towerDiagShift (Functor.ofOpSequence (X := fun _ => X) (fun _ => f)))
        (AmbientTower.towerCoherentEval (Functor.ofOpSequence (X := fun _ => X) (fun _ => f))) ≫
        Pi.π (fun m : ULift.{u + 1} ℕ =>
          (Functor.ofOpSequence (X := fun _ => X) (fun _ => f)).obj (op m.down)) ⟨n⟩ := by
  dsimp only [seqTowerProj, seqProdProj]
  exact congrArg (pullback.fst _ _ ≫ ·) (Category.comp_id _)

private noncomputable def seqTowerIso {X : SSet.{u + 1}} (f : X ⟶ X) (n : ℕ) :
    AmbientTower.towerHomotopyEqualizer (Functor.ofOpSequence (X := fun _ => X) (fun _ => f)) ⟶
      (ihom J).obj X :=
  pullback.snd _ _ ≫ (ihom J).map (seqProdProj f n)

private theorem seqTowerIso_comp_ev0 {X : SSet.{u + 1}} (f : X ⟶ X) (n : ℕ) :
    seqTowerIso f n ≫ evalAtVertex SSet.coherentIso.x₀ X = seqTowerProj f n := by
  let Y := Functor.ofOpSequence (X := fun _ => X) (fun _ => f)
  have hcond := congrArg (· ≫ fst _ _ ≫ seqProdProj f n)
    (pullback.condition (f := AmbientTower.towerDiagShift Y) (g := AmbientTower.towerCoherentEval Y))
  dsimp only [AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval] at hcond
  rw [Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
    Category.assoc, CartesianMonoidalCategory.lift_fst_assoc] at hcond
  dsimp only [seqTowerIso, seqTowerProj]
  rw [Category.assoc, ihom_map_comp_evalAtVertex]
  exact hcond.symm

private theorem seqTowerIso_comp_ev1 {X : SSet.{u + 1}} (f : X ⟶ X) (n : ℕ) :
    seqTowerIso f n ≫ evalAtVertex SSet.coherentIso.x₁ X = seqTowerProj f (n + 1) ≫ f := by
  let Y := Functor.ofOpSequence (X := fun _ => X) (fun _ => f)
  have hcond := congrArg (· ≫ snd (AmbientTower.towerProduct Y) (AmbientTower.towerProduct Y) ≫ seqProdProj f n)
    (pullback.condition (f := AmbientTower.towerDiagShift Y) (g := AmbientTower.towerCoherentEval Y))
  have hd : AmbientTower.towerDiagShift Y ≫ snd (AmbientTower.towerProduct Y) (AmbientTower.towerProduct Y) =
      AmbientTower.towerShift Y := CartesianMonoidalCategory.lift_snd _ _
  have hc : AmbientTower.towerCoherentEval Y ≫ snd (AmbientTower.towerProduct Y) (AmbientTower.towerProduct Y) =
      evalAtVertex SSet.coherentIso.x₁ (AmbientTower.towerProduct Y) := CartesianMonoidalCategory.lift_snd _ _
  rw [Category.assoc, Category.assoc, ← Category.assoc (AmbientTower.towerDiagShift Y), hd,
    seqShift_comp_proj,
    ← Category.assoc (AmbientTower.towerCoherentEval Y), hc] at hcond
  dsimp only [seqTowerIso, seqTowerProj]
  rw [Category.assoc, ihom_map_comp_evalAtVertex, ← hcond, Category.assoc]

private theorem uncurry_app_zero_eq_functionSpaceVertexEquiv_symm {K X Y : SSet.{u + 1}}
    (f : X ⟶ (ihom K).obj Y) (k : K _⦋0⦌) (x : X _⦋0⦌) :
    (uncurry f).app (op ⦋0⦌) ((k, x) : (K ⊗ X) _⦋0⦌) =
      ((functionSpaceVertexEquiv K Y).symm (f.app (op ⦋0⦌) x)).app (op ⦋0⦌) k := by
  rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app]
  let kx : (K ⊗ X) _⦋0⦌ := (k, x)
  have hconst : SSet.const (X := (Δ[0] : SSet.{u + 1})) kx ≫ uncurry f =
      SSet.const (X := (Δ[0] : SSet.{u + 1})) k ≫ lift (𝟙 K) (SSet.const x) ≫ uncurry f := by
    rw [← Category.assoc]
    refine congrArg (· ≫ uncurry f) ?_
    apply CartesianMonoidalCategory.hom_ext <;> (simp [SSet.comp_const]; rfl)
  have h' := congrArg SSet.yonedaEquiv hconst
  rw [SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
  exact h'

/-- Strict isomorphism between `Sp(T)` (spectrum objects in the loop tower `T`) and the homotopy
limit of the loop tower `⋯ → Sp(D) → Sp(D)`. -/
private noncomputable def spectrumObjectsLoopTowerIso {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsPointed D) (hpD : AdmitsPullbacks D)
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t)
    {L_Sp : (spectrumObjects D : SSet.{u + 1}) ⟶ (spectrumObjects D : SSet.{u + 1})}
    (hL_Sp : L_Sp ≫ (spectrumObjects D).ι =
      (spectrumObjects D).ι ≫ (ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).map (loopFunctor t)) :
    (spectrumObjects (AmbientTower.towerHomotopyEqualizer
      (Functor.ofOpSequence (X := fun _ => D) (fun _ => loopFunctor t))) : SSet.{u + 1}) ≅
    AmbientTower.towerHomotopyEqualizer
      (Functor.ofOpSequence (X := fun _ => (spectrumObjects D : SSet.{u + 1})) (fun _ => L_Sp)) := by
  let A : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let Ω : D ⟶ D := loopFunctor t
  let Y : ℕᵒᵖ ⥤ SSet.{u + 1} := Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)
  let T : SSet.{u + 1} := AmbientTower.towerHomotopyEqualizer Y
  let E_D := spectrumObjects D
  let E_T := spectrumObjects T
  let Y_Sp : ℕᵒᵖ ⥤ SSet.{u + 1} := Functor.ofOpSequence (X := fun _ => (E_D : SSet.{u + 1})) (fun _ => L_Sp)
  let T_Sp : SSet.{u + 1} := AmbientTower.towerHomotopyEqualizer Y_Sp
  have : A.Quasicategory := pointedFiniteSpaces_quasicategory
  have : ∀ n, (Y.obj (op n)).Quasicategory := fun _ => inferInstanceAs D.Quasicategory
  have : T.Quasicategory := quasicategory_towerHomotopyEqualizer Y
  have : ((ihom A).obj D).Quasicategory := functorSimplicialSet_quasicategory A D
  have : ((ihom A).obj T).Quasicategory := functorSimplicialSet_quasicategory A T
  let π (n : ℕ) : T ⟶ D := seqTowerProj Ω n
  let α_map (n : ℕ) : T ⟶ (ihom J).obj D := seqTowerIso Ω n
  have h0 (n : ℕ) : α_map n ≫ evalAtVertex SSet.coherentIso.x₀ D = π n :=
    seqTowerIso_comp_ev0 Ω n
  have h1 (n : ℕ) : α_map n ≫ evalAtVertex SSet.coherentIso.x₁ D = π (n + 1) ≫ Ω :=
    seqTowerIso_comp_ev1 Ω n
  -- Levelwise detection of `IsFinal` and `IsPullbackSquare` in `T`.
  have hlim_empty := ht.limitDiagrams_loopTower (K := ⊥_ SSet.{u + 1}) hD hpD fun _ => by
    obtain ⟨zD, hzD⟩ := hD
    refine ⟨SSet.const zD, (initialIsInitial (C := SSet.{u + 1})).hom_ext _ _, ?_⟩
    change IsLimitDiagram (SSet.const zD : simplicialJoin (Δ[0] : SSet.{u + 1}) (⊥_ SSet.{u + 1}) ⟶ D)
    rw [isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u + 1})),
      SSet.comp_const, SSet.yonedaEquiv_const]
    exact hzD.2
  have hlim_pb := ht.limitDiagrams_loopTower hD hpD hpD
  have hfinal_iff (x : T _⦋0⦌) : IsFinal T x ↔ ∀ n, IsFinal D ((π n).app (op ⦋0⦌) x) := by
    have h1' : IsFinal T x ↔ IsLimitDiagram (SSet.const x : simplicialLeftCone (⊥_ SSet.{u + 1}) ⟶ T) := by
      change _ ↔ IsLimitDiagram (SSet.const x : simplicialJoin (Δ[0] : SSet.{u + 1}) (⊥_ SSet.{u + 1}) ⟶ T)
      rw [isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u + 1})),
        SSet.comp_const, SSet.yonedaEquiv_const]
    rw [h1', hlim_empty.2]
    refine forall_congr' fun n => ?_
    rw [← seqTowerProj_eq_pi Ω n]
    change IsLimitDiagram ((SSet.const x : simplicialJoin (Δ[0] : SSet.{u + 1}) (⊥_ SSet.{u + 1}) ⟶ T) ≫ π n) ↔ _
    rw [SSet.const_comp, isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u + 1})),
      SSet.comp_const, SSet.yonedaEquiv_const]
  have hpb_iff (σ : Q ⟶ T) : IsPullbackSquare σ ↔ ∀ n, IsPullbackSquare (σ ≫ π n) :=
    (hlim_pb.2 (horn22LeftConeIsoSquare.hom ≫ σ)).trans <| forall_congr' fun n => by
      have heq : (horn22LeftConeIsoSquare.hom ≫ σ) ≫
          pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
            Pi.π (fun m : ULift.{u + 1} ℕ => Y.obj (op m.down)) ⟨n⟩ =
          horn22LeftConeIsoSquare.hom ≫ σ ≫ π n := by
        rw [← seqTowerProj_eq_pi Ω n]
        exact Category.assoc horn22LeftConeIsoSquare.hom σ (π n)
      exact iff_of_eq (congrArg IsLimitDiagram heq)
  have hspec_iff (F : A ⟶ T) :
      (IsExcisive F ∧ IsReduced F) ↔ ∀ n, IsExcisive (F ≫ π n) ∧ IsReduced (F ≫ π n) := by
    constructor
    · rintro ⟨he, hr⟩ n
      exact ⟨fun σ hσ => by rw [← Category.assoc]; exact (hpb_iff (σ ≫ F)).mp (he σ hσ) n,
        fun a ha => (hfinal_iff (F.app (op ⦋0⦌) a)).mp (hr a ha) n⟩
    · intro h
      refine ⟨fun σ hσ => (hpb_iff (σ ≫ F)).mpr fun n => ?_,
        fun a ha => (hfinal_iff (F.app (op ⦋0⦌) a)).mpr fun n => (h n).2 a ha⟩
      rw [Category.assoc]
      exact (h n).1 σ hσ
  have hmem_E_iff {X : SSet.{u + 1}} [X.Quasicategory] (B : ((ihom A).obj X).Subcomplex)
      (hB : B = reducedExcisiveFunctors A X) {K : SSet.{u + 1}} (f : K ⟶ (ihom A).obj X) :
      Subcomplex.range f ≤ B ↔ ∀ k : K _⦋0⦌,
        let F := (functionSpaceVertexEquiv A X).symm (f.app (op ⦋0⦌) k)
        IsExcisive F ∧ IsReduced F := by
    subst hB
    constructor
    · intro h k
      have hk := h (op ⦋0⦌) ⟨k, rfl⟩
      exact ⟨(mem_fullSubcategory_obj_zero _ _).mp hk.1,
        (mem_fullSubcategory_obj_zero _ _).mp hk.2⟩
    · intro h
      refine le_inf (range_le_fullSubcategory_of_vertices _ _ fun k => (h k).1)
        (range_le_fullSubcategory_of_vertices _ _ fun k => (h k).2)
  -- Forward map `toTower : E_T ⟶ T_Sp`.
  have hlevel_mem (n : ℕ) : Subcomplex.range (E_T.ι ≫ (ihom A).map (π n)) ≤ E_D := by
    rw [hmem_E_iff E_D rfl]
    intro x
    have hx : IsExcisive ((functionSpaceVertexEquiv A T).symm x.val) ∧
        IsReduced ((functionSpaceVertexEquiv A T).symm x.val) :=
      ⟨(mem_fullSubcategory_obj_zero _ _).mp x.property.1,
        (mem_fullSubcategory_obj_zero _ _).mp x.property.2⟩
    have heq : (functionSpaceVertexEquiv A D).symm ((E_T.ι ≫ (ihom A).map (π n)).app (op ⦋0⦌) x) =
        (functionSpaceVertexEquiv A T).symm x.val ≫ π n := by
      change (functionSpaceVertexEquiv A D).symm (((ihom A).map (π n)).app (op ⦋0⦌) x.val) = _
      conv_lhs => rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv A T) x.val]
      rw [functionSpaceVertexEquiv_post, Equiv.symm_apply_apply]
    rw [heq]
    exact (hspec_iff _).mp hx n
  let toLevel (n : ℕ) : (E_T : SSet.{u + 1}) ⟶ (E_D : SSet.{u + 1}) :=
    Subcomplex.lift (E_T.ι ≫ (ihom A).map (π n)) (hlevel_mem n)
  have hpath_mem (n : ℕ) :
      Subcomplex.range (uncurry (E_T.ι ≫ (ihom A).map (α_map n) ≫ (functorSwapIso A J D).hom)) ≤ E_D := by
    rw [hmem_E_iff E_D rfl]
    rintro ⟨j, x⟩
    let g : J ⟶ (ihom A).obj D := (functionSpaceVertexEquiv J ((ihom A).obj D)).symm
      ((E_T.ι ≫ (ihom A).map (α_map n) ≫ (functorSwapIso A J D).hom).app (op ⦋0⦌) x)
    have hval : (uncurry (E_T.ι ≫ (ihom A).map (α_map n) ≫ (functorSwapIso A J D).hom)).app (op ⦋0⦌) (j, x) =
        g.app (op ⦋0⦌) j :=
      uncurry_app_zero_eq_functionSpaceVertexEquiv_symm
        (E_T.ι ≫ (ihom A).map (α_map n) ≫ (functorSwapIso A J D).hom) j x
    have hx₀ : g.app (op ⦋0⦌) SSet.coherentIso.x₀ ∈ E_D.obj (op ⦋0⦌) := by
      have hev0 : g.app (op ⦋0⦌) SSet.coherentIso.x₀ = (E_T.ι ≫ (ihom A).map (π n)).app (op ⦋0⦌) x := by
        dsimp only [g]
        rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
        change (E_T.ι ≫ (ihom A).map (α_map n) ≫ (functorSwapIso A J D).hom ≫
          evalAtVertex SSet.coherentIso.x₀ ((ihom A).obj D)).app (op ⦋0⦌) x = _
        rw [functorSwapIso_hom_evalAtVertex, ← Functor.map_comp, h0 n]
      rw [hev0]
      exact hlevel_mem n (op ⦋0⦌) ⟨x, rfl⟩
    have hj := mem_reducedExcisiveFunctors_of_coherentIso g hx₀ j
    rw [hval]
    exact ⟨(mem_fullSubcategory_obj_zero _ _).mp hj.1,
      (mem_fullSubcategory_obj_zero _ _).mp hj.2⟩
  let toPath (n : ℕ) : (E_T : SSet.{u + 1}) ⟶ (ihom J).obj (E_D : SSet.{u + 1}) :=
    curry (Subcomplex.lift (uncurry (E_T.ι ≫ (ihom A).map (α_map n) ≫ (functorSwapIso A J D).hom))
      (hpath_mem n))
  have htoPath_ι (n : ℕ) : toPath n ≫ (ihom J).map E_D.ι =
      E_T.ι ≫ (ihom A).map (α_map n) ≫ (functorSwapIso A J D).hom := by
    apply uncurry_injective
    dsimp only [toPath]
    rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]
  let toProd : (E_T : SSet.{u + 1}) ⟶ AmbientTower.towerProduct Y_Sp :=
    seqProdLift L_Sp toLevel
  let toPaths : (E_T : SSet.{u + 1}) ⟶ (ihom J).obj (AmbientTower.towerProduct Y_Sp) :=
    curry (seqProdLift L_Sp fun n => uncurry (toPath n))
  have htoPaths_π (n : ℕ) :
      toPaths ≫ (ihom J).map (seqProdProj L_Sp n) = toPath n := by
    apply uncurry_injective
    dsimp only [toPaths]
    rw [uncurry_natural_right, uncurry_curry, seqProdLift_comp_proj]
  have hto_compat : toProd ≫ AmbientTower.towerDiagShift Y_Sp =
      toPaths ≫ AmbientTower.towerCoherentEval Y_Sp := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval,
        CartesianMonoidalCategory.lift_fst, Category.comp_id]
      apply seqProd_hom_ext L_Sp; intro n
      rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc toPaths, htoPaths_π n]
      apply (cancel_mono E_D.ι).mp
      rw [Category.assoc, Category.assoc (toPath n), ← ihom_map_comp_evalAtVertex,
        ← Category.assoc (toPath n), htoPath_ι n,
        Category.assoc, Category.assoc, functorSwapIso_hom_evalAtVertex, ← Functor.map_comp,
        h0 n]
      dsimp only [toProd, toLevel]
      rw [← Category.assoc, seqProdLift_comp_proj, Subcomplex.lift_ι]
    · simp only [Category.assoc, AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval,
        CartesianMonoidalCategory.lift_snd]
      apply seqProd_hom_ext L_Sp; intro n
      rw [Category.assoc, seqShift_comp_proj, Category.assoc, ← ihom_map_comp_evalAtVertex,
        ← Category.assoc toPaths, htoPaths_π n]
      apply (cancel_mono E_D.ι).mp
      rw [Category.assoc, Category.assoc (toPath n), ← ihom_map_comp_evalAtVertex,
        ← Category.assoc (toPath n), htoPath_ι n,
        Category.assoc, Category.assoc, Category.assoc, functorSwapIso_hom_evalAtVertex,
        ← Functor.map_comp, h1 n, Functor.map_comp, ← Category.assoc E_T.ι]
      dsimp only [toProd, toLevel]
      rw [hL_Sp, ← Category.assoc (seqProdLift _ _), seqProdLift_comp_proj,
        Subcomplex.lift_ι_assoc]
  let toTower : (E_T : SSet.{u + 1}) ⟶ T_Sp := pullback.lift toProd toPaths hto_compat
  -- Backward map `fromTower : T_Sp ⟶ E_T`.
  let q_Sp (n : ℕ) : T_Sp ⟶ (E_D : SSet.{u + 1}) := seqTowerProj L_Sp n
  let β_Sp (n : ℕ) : T_Sp ⟶ (ihom J).obj (E_D : SSet.{u + 1}) := seqTowerIso L_Sp n
  have hβ0 (n : ℕ) : β_Sp n ≫ evalAtVertex SSet.coherentIso.x₀ (E_D : SSet.{u + 1}) = q_Sp n :=
    seqTowerIso_comp_ev0 L_Sp n
  have hβ1 (n : ℕ) : β_Sp n ≫ evalAtVertex SSet.coherentIso.x₁ (E_D : SSet.{u + 1}) = q_Sp (n + 1) ≫ L_Sp :=
    seqTowerIso_comp_ev1 L_Sp n
  let rawProd : A ⊗ T_Sp ⟶ AmbientTower.towerProduct Y :=
    seqProdLift Ω fun n => uncurry (q_Sp n ≫ E_D.ι)
  let rawPaths : A ⊗ T_Sp ⟶ (ihom J).obj (AmbientTower.towerProduct Y) :=
    curry (seqProdLift Ω fun n =>
      uncurry (uncurry (β_Sp n ≫ (ihom J).map E_D.ι ≫ (functorSwapIso A J D).inv)))
  have hrawPaths_π (n : ℕ) :
      rawPaths ≫ (ihom J).map (seqProdProj Ω n) =
      uncurry (β_Sp n ≫ (ihom J).map E_D.ι ≫ (functorSwapIso A J D).inv) := by
    apply uncurry_injective
    dsimp only [rawPaths]
    rw [uncurry_natural_right, uncurry_curry, seqProdLift_comp_proj]
  have hswap_inv_ev (v : J _⦋0⦌) :
      (functorSwapIso A J D).inv ≫ (ihom A).map (evalAtVertex v D) =
        evalAtVertex v ((ihom A).obj D) := by
    rw [← functorSwapIso_hom_evalAtVertex A J D v, Iso.inv_hom_id_assoc]
  have hraw_compat : rawProd ≫ AmbientTower.towerDiagShift Y =
      rawPaths ≫ AmbientTower.towerCoherentEval Y := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval,
        CartesianMonoidalCategory.lift_fst, Category.comp_id]
      apply seqProd_hom_ext Ω; intro n
      rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc rawPaths, hrawPaths_π n,
        ← uncurry_natural_right, Category.assoc, Category.assoc, hswap_inv_ev,
        ihom_map_comp_evalAtVertex, ← Category.assoc, hβ0 n]
      dsimp only [rawProd]; rw [seqProdLift_comp_proj]
    · simp only [Category.assoc, AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval,
        CartesianMonoidalCategory.lift_snd]
      apply seqProd_hom_ext Ω; intro n
      rw [Category.assoc, seqShift_comp_proj, Category.assoc, ← ihom_map_comp_evalAtVertex,
        ← Category.assoc rawPaths, hrawPaths_π n,
        ← uncurry_natural_right, Category.assoc, Category.assoc, hswap_inv_ev,
        ihom_map_comp_evalAtVertex, ← Category.assoc (β_Sp n), hβ1 n,
        Category.assoc (q_Sp (n + 1)), hL_Sp, ← Category.assoc (q_Sp (n + 1)), uncurry_natural_right]
      dsimp only [rawProd]; rw [← Category.assoc, seqProdLift_comp_proj]
  let raw : A ⊗ T_Sp ⟶ T := pullback.lift rawProd rawPaths hraw_compat
  have hraw_π (n : ℕ) : curry raw ≫ (ihom A).map (π n) = q_Sp n ≫ E_D.ι := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry]
    dsimp only [raw, π, seqTowerProj, rawProd]
    rw [pullback.lift_fst_assoc, seqProdLift_comp_proj]
  have hraw_α (n : ℕ) : curry raw ≫ (ihom A).map (α_map n) ≫ (functorSwapIso A J D).hom =
      β_Sp n ≫ (ihom J).map E_D.ι := by
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry]
    dsimp only [raw, α_map, seqTowerIso]
    rw [pullback.lift_snd_assoc, hrawPaths_π n, Category.assoc]
  have hfrom_mem : Subcomplex.range (curry raw) ≤ E_T := by
    rw [hmem_E_iff E_T rfl]
    intro x
    rw [hspec_iff]
    intro n
    have hcomp : (functionSpaceVertexEquiv A T).symm ((curry raw).app (op ⦋0⦌) x) ≫ π n =
        (functionSpaceVertexEquiv A D).symm ((q_Sp n ≫ E_D.ι).app (op ⦋0⦌) x) := by
      apply (functionSpaceVertexEquiv A D).injective
      rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hraw_π n) (op ⦋0⦌)) x
    rw [hcomp]
    have hx := ((q_Sp n).app (op ⦋0⦌) x).property
    exact ⟨(mem_fullSubcategory_obj_zero _ _).mp hx.1,
      (mem_fullSubcategory_obj_zero _ _).mp hx.2⟩
  let fromTower : T_Sp ⟶ (E_T : SSet.{u + 1}) := Subcomplex.lift (curry raw) hfrom_mem
  refine ⟨toTower, fromTower, ?_, ?_⟩
  · apply (cancel_mono E_T.ι).mp
    rw [Category.assoc, Category.id_comp]
    dsimp only [fromTower]
    rw [Subcomplex.lift_ι]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    apply pullback.hom_ext
    · apply seqProd_hom_ext Ω; intro n
      dsimp only [raw, rawProd]
      rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, seqProdLift_comp_proj,
        ← uncurry_natural_left]
      have hq : toTower ≫ q_Sp n = toLevel n := by
        dsimp only [toTower, q_Sp, seqTowerProj, toProd]
        rw [pullback.lift_fst_assoc, seqProdLift_comp_proj]
      rw [← Category.assoc, hq]
      dsimp only [toLevel]
      rw [Subcomplex.lift_ι, uncurry_natural_right]
      rfl
    · apply uncurry_injective; apply seqProd_hom_ext Ω; intro n
      have h1' : (A ◁ toTower) ≫ raw ≫ pullback.snd _ _ ≫ (ihom J).map (seqProdProj Ω n) =
          uncurry (toTower ≫ β_Sp n ≫ (ihom J).map E_D.ι ≫ (functorSwapIso A J D).inv) := by
        dsimp only [raw]
        rw [pullback.lift_snd_assoc, hrawPaths_π n, ← uncurry_natural_left]
      have hβ : toTower ≫ β_Sp n = toPath n := by
        dsimp only [toTower, β_Sp, seqTowerIso]
        rw [pullback.lift_snd_assoc, htoPaths_π n]
      have h2' : uncurry (toTower ≫ β_Sp n ≫ (ihom J).map E_D.ι ≫ (functorSwapIso A J D).inv) =
          uncurry E_T.ι ≫ pullback.snd _ _ ≫ (ihom J).map (seqProdProj Ω n) := by
        rw [← Category.assoc toTower, hβ, ← Category.assoc (toPath n), htoPath_ι n,
          Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, uncurry_natural_right]
        rfl
      rw [← uncurry_natural_right, ← uncurry_natural_right, Category.assoc, Category.assoc,
        Category.assoc]
      exact congrArg uncurry (h1'.trans h2')
  · apply pullback.hom_ext
    · apply seqProd_hom_ext L_Sp; intro n
      rw [Category.assoc, Category.id_comp]
      dsimp only [toTower, toProd]
      rw [Category.assoc, pullback.lift_fst_assoc, seqProdLift_comp_proj]
      apply (cancel_mono E_D.ι).mp
      dsimp only [toLevel, fromTower]
      rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hraw_π n]
      rfl
    · apply uncurry_injective; apply seqProd_hom_ext L_Sp; intro n
      have hstep : fromTower ≫ toTower ≫ β_Sp n = β_Sp n := by
        have hβ : toTower ≫ β_Sp n = toPath n := by
          dsimp only [toTower, β_Sp, seqTowerIso]; rw [pullback.lift_snd_assoc, htoPaths_π n]
        rw [hβ]
        apply (cancel_mono ((ihom J).map E_D.ι)).mp
        rw [Category.assoc, htoPath_ι n]
        dsimp only [fromTower]
        rw [Subcomplex.lift_ι_assoc, hraw_α n]
      rw [Category.assoc, Category.id_comp, ← uncurry_natural_right, ← uncurry_natural_right,
        Category.assoc, Category.assoc]
      exact congrArg uncurry hstep

/-- Higher Algebra, Proposition 1.4.2.24 (p. 147): for a pointed quasicategory `D` admitting
finite limits and any loop section `t` on `D`, `Sp(D)` is categorically equivalent to the homotopy
limit of the loop tower on `D`. -/
theorem exists_categoricalEquivalence_spectrumObjects_loopTower {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsPointed D) (hlim : AdmitsFiniteLimits D)
    {t : D ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj D} (ht : IsLoopSection t) :
    let Ω : D ⟶ D := loopFunctor t
    let Y : ℕᵒᵖ ⥤ SSet.{u + 1} := Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)
    ∃ e : (spectrumObjects D : SSet.{u + 1}) ⟶ AmbientTower.towerHomotopyEqualizer Y,
      SimplicialMap.IsCategoricalEquivalence e := by
  intro Ω Y
  let A : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let T : SSet.{u + 1} := AmbientTower.towerHomotopyEqualizer Y
  have : A.Quasicategory := pointedFiniteSpaces_quasicategory
  have : ∀ n, (Y.obj (op n)).Quasicategory := fun _ => inferInstanceAs D.Quasicategory
  have : T.Quasicategory := quasicategory_towerHomotopyEqualizer Y
  have hpD : AdmitsPullbacks D := fun p =>
    (admitsFiniteLimits_iff_exists_isLimitDiagram D).mp hlim (Λ[2, 2] : SSet.{u + 1}) p
  have hA_pt : IsPointed A := isPointed_pointedFiniteSpaces
  have hA_po : AdmitsPushouts A :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts A).mp
      admitsFiniteColimits_pointedFiniteSpaces).2
  -- Postcomposition by `Ω` on `Sp(D)` is a categorical equivalence (via `preSuspension_postLoop`).
  obtain ⟨sA, hsA⟩ := exists_isSuspensionSection hA_pt (hasCofiber_of_admitsPushouts hA_pt hA_po)
  obtain ⟨T_Sp_fun, L_Sp, -, hL_Sp, hTL, hLT, -⟩ :=
    preSuspension_postLoop hA_pt hA_po hD hpD hsA ht
  have : (reducedExcisiveFunctors A D : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors A D
  have : (spectrumObjects D : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors A D
  have hL_Sp_eq : SSet.categoricalEquivalences L_Sp :=
    (SSet.categoricalEquivalences_iff_exists_inverse L_Sp).mpr
      ⟨T_Sp_fun,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hLT,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hTL⟩
  -- Build the tower of equivalences `Y_Sp` with transition maps `L_Sp`.
  let Y_Sp : ℕᵒᵖ ⥤ SSet.{u + 1} :=
    Functor.ofOpSequence (X := fun _ => (spectrumObjects D : SSet.{u + 1})) (fun _ => L_Sp)
  have : ∀ n, (Y_Sp.obj (op n)).Quasicategory := fun _ =>
    quasicategory_reducedExcisiveFunctors A D
  have : (AmbientTower.towerHomotopyEqualizer Y_Sp).Quasicategory :=
    quasicategory_towerHomotopyEqualizer Y_Sp
  -- Projection to degree 0 is a trivial Kan fibration, hence has a section `s₀` which is an equivalence.
  let p₀ : AmbientTower.towerHomotopyEqualizer Y_Sp ⟶ (spectrumObjects D : SSet.{u + 1}) :=
    pullback.fst (AmbientTower.towerDiagShift Y_Sp) (AmbientTower.towerCoherentEval Y_Sp) ≫
      Pi.π (fun m : ULift.{u + 1} ℕ => Y_Sp.obj (op m.down)) ⟨0⟩
  have hp₀_triv : trivialKanFibrations p₀ := by
    refine trivialKanFibrations_towerHead Y_Sp fun n => ?_
    have hmap : Y_Sp.map (homOfLE (Nat.le_succ n)).op = L_Sp :=
      Functor.ofOpSequence_map_homOfLE_succ
        (X := fun _ => (spectrumObjects D : SSet.{u + 1})) (fun _ => L_Sp) n
    rw [hmap]
    exact hL_Sp_eq
  obtain ⟨s₀, hs₀⟩ := exists_section_of_trivialKanFibrations hp₀_triv
  have hp₀_eq : SimplicialMap.IsCategoricalEquivalence p₀ :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences p₀
      (categoricalEquivalence_of_rlp_monomorphisms (by
        rw [← trivialKanFibrations_eq_rlp_monomorphisms]; exact hp₀_triv))
  have hs₀_eq : SimplicialMap.IsCategoricalEquivalence s₀ :=
    SimplicialMap.IsCategoricalEquivalence.of_postcomp hp₀_eq (by
      rw [hs₀]; exact SimplicialMap.IsCategoricalEquivalence.id _)
  -- Strict isomorphism `Sp(T) ≅ towerHomotopyEqualizer Y_Sp`.
  let isoSp := spectrumObjectsLoopTowerIso hD hpD ht hL_Sp
  have hiso_inv_eq : SimplicialMap.IsCategoricalEquivalence isoSp.inv :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences isoSp.inv
      (SSet.categoricalEquivalences.of_isIso isoSp.inv)
  -- `T` is stable, so `Ω∞ : Sp(T) ⟶ T` is a categorical equivalence (Proposition 1.4.2.21).
  have hT_stable : IsStable T := isStable_loopTower hD hlim ht
  obtain ⟨z0⟩ := nonempty_zeroSphere.{u}
  have hω_eq : SimplicialMap.IsCategoricalEquivalence (omegaInfinity T z0) :=
    isCategoricalEquivalence_omegaInfinity_of_isStable T hT_stable z0
  exact ⟨s₀ ≫ isoSp.inv ≫ omegaInfinity T z0, hs₀_eq.comp (hiso_inv_eq.comp hω_eq)⟩

/-- Higher Algebra, Remark 1.4.2.25 (p. 147): for any quasicategory `C` admitting finite limits,
a functorial choice of loop squares exists on `C∗ = pointedObjects C`, and for any such choice
`Sp(C)` is categorically equivalent to the homotopy limit of the loop tower on `C∗`. -/
theorem spectrumObjects_pointedLoopTower {C : SSet.{u + 1}} [C.Quasicategory]
    (hlim : AdmitsFiniteLimits C) :
    let D : SSet.{u + 1} := pointedObjects C
    let Q := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]
    (∃ t : D ⟶ (ihom Q).obj D, IsLoopSection t) ∧
      ∀ t : D ⟶ (ihom Q).obj D, IsLoopSection t →
        let Ω : D ⟶ D := loopFunctor t
        let Y : ℕᵒᵖ ⥤ SSet.{u + 1} := Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)
        ∃ e : (spectrumObjects C : SSet.{u + 1}) ⟶ AmbientTower.towerHomotopyEqualizer Y,
          SimplicialMap.IsCategoricalEquivalence e := by
  intro D Q
  have : D.Quasicategory := inferInstance
  have : D.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have htC : ∃ t, IsFinal C t := exists_isFinal_of_admitsFiniteColimits_op hlim
  have hpC : AdmitsPullbacks C := fun p =>
    (admitsFiniteLimits_iff_exists_isLimitDiagram C).mp hlim (Λ[2, 2] : SSet.{u + 1}) p
  have hD_pt : IsPointed D := exists_isZeroObject_pointedObjects htC
  have hpD : AdmitsPullbacks D := fun p => by
    obtain ⟨q, hq, hl, -⟩ := exists_isLimitDiagram_pointedObjects hpC p
    exact ⟨q, hq, hl⟩
  have hD_lim : AdmitsFiniteLimits D := by
    obtain ⟨zD, hzD⟩ := hD_pt
    exact (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts D.op).mpr
      ⟨⟨_, ((isZero_op_iff zD).mpr hzD).1⟩, admitsPushouts_op_of_admitsPullbacks hpD⟩
  refine ⟨exists_isLoopSection hD_pt (hasFiber_of_admitsPullbacks hD_pt hpD), fun t ht => ?_⟩
  have : (pointedFiniteSpaces.{u} : SSet.{u + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  obtain ⟨f, -, hf_triv⟩ :=
    exists_trivialKanFibration_reducedExcisiveFunctors isPointed_pointedFiniteSpaces htC hpC
  obtain ⟨sec, hsec⟩ := exists_section_of_trivialKanFibrations hf_triv
  have hf_eq : SimplicialMap.IsCategoricalEquivalence f :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f
      (categoricalEquivalence_of_rlp_monomorphisms (by
        rw [← trivialKanFibrations_eq_rlp_monomorphisms]; exact hf_triv))
  have hsec_eq : SimplicialMap.IsCategoricalEquivalence sec :=
    SimplicialMap.IsCategoricalEquivalence.of_postcomp hf_eq (by
      rw [hsec]; exact SimplicialMap.IsCategoricalEquivalence.id _)
  obtain ⟨eD, heD⟩ := exists_categoricalEquivalence_spectrumObjects_loopTower hD_pt hD_lim ht
  exact ⟨sec ≫ eD, hsec_eq.comp heD⟩

end HigherAlgebra.Spectra
