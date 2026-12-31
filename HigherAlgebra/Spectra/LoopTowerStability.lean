module

public import HigherAlgebra.Pointed.LoopTower
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.Limits.TowerColimits
import HigherAlgebra.Limits.TowerLimits
import HigherAlgebra.Limits.TowerProjection
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.LoopFunctor
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategories.TransformationComponents
import HigherAlgebra.Spectra.DoubleLoopSymmetry
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.SuspensionEquivalence
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter2.CoherentIsomorphismGluing
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.AdjunctionUnitExchange
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.PostnikovTowerLimits
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionKanEdges
import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.InnerFibrationEdgeRepresentative
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory

/-!
# Stability of the loop tower

Let `D` be a pointed quasicategory admitting finite limits and let `t` be a loop section on `D`
with loop functor `Ω = loopFunctor t`. We show that the homotopy limit `T = lim (⋯ → D → D)` of
the loop tower `Ω` is a stable quasicategory (`isStable_loopTower`).

Key ingredients:
1. `T` is pointed and admits pullbacks, and equivalences in `T` are detected levelwise.
2. Compatible families of natural isomorphisms `(F ≫ π_n ≅ G ≫ π_n)_n` into `T` lift to a
   homotopy `AreHomotopic F G` into `T` (`areHomotopic_into_loopTower`).
3. Levelwise `Ω` (`Ω_star`) is a categorical equivalence on `T`, with inverse `shift_T`.
4. Any intrinsic loop functor `Ω_T` on `T` is homotopic to `Ω_star`: using `doubleLoop_symmetry`
   (`swap = Ω(inv) = inv(Ω)` and `swap² = 𝟙`), twisting the levelwise comparison `β_n : Ω_T ≫ π_n ≅ π_n ≫ Ω`
   by `inv` at odd levels cancels the sign discrepancy `swap` between consecutive levels.
5. Dualizing to `Tᵒᵖ` and applying `isStable_of_categoricalEquivalences_suspension` yields
   `IsStable T`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HigherToposTheory.CoefficientSheafIntersection
  (functorSwapIso functorSwapIso_hom_evalAtVertex)
open HigherToposTheory.LeftExactInfinityCategories
  (AdmitsFiniteLimits admitsFiniteLimits_iff_exists_isLimitDiagram)
open HigherToposTheory.SliceClassification (homEdge homotopyPostcomp homotopyPrecomp)
open LeanFormalizations.Quasicategories (IsPointed IsZero IsInitial IsFinal)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

private abbrev Q := (Δ[1] : SSet.{u}) ⊗ Δ[1]
private abbrev J := SSet.coherentIso.{u}

private def homotopyCast {K C : SSet.{u}} {f f' g g' : K ⟶ C}
    (hf : f = f') (hg : g = g') (H : SSet.Homotopy f g) : SSet.Homotopy f' g' :=
  hf ▸ hg ▸ H

private theorem homotopyCast_h {K C : SSet.{u}} {f g f' g' : K ⟶ C}
    (hf : f = f') (hg : g = g') (H : SSet.Homotopy f g) :
    (homotopyCast hf hg H).h = H.h := by
  subst hf hg; rfl

private theorem natTransWhiskerLeft_eq {L K Y : SSet.{u}} (k : L ⟶ K) {f g : K ⟶ Y}
    {f' g' : L ⟶ Y} (hf : k ≫ f = f') (hg : k ≫ g = g') :
    ∃ p q, natTransWhiskerLeft k hf hg =
      fun φ ↦ eqToHom p ≫ (mapHomotopyCategory ((pre k).app Y)).map φ ≫ eqToHom q :=
  ⟨_, _, rfl⟩

private theorem natTransWhiskerRight_eq {K Y Z : SSet.{u}} (h : Y ⟶ Z) {f g : K ⟶ Y}
    {f' g' : K ⟶ Z} (hf : f ≫ h = f') (hg : g ≫ h = g') :
    ∃ p q, natTransWhiskerRight h hf hg =
      fun φ ↦ eqToHom p ≫ (mapHomotopyCategory ((ihom K).map h)).map φ ≫ eqToHom q :=
  ⟨_, _, rfl⟩

private theorem hasSquareMap_eqToHom {C : SSet.{u}}
    {q q' : ((ihom Q).obj C) _⦋0⦌}
    {X₁ X₂ X₁' X₂' Y₁ Y₂ Y₁' Y₂' : C _⦋0⦌}
    {φ : mk X₁ ⟶ mk X₁'} {ψ : mk Y₁ ⟶ mk Y₁'}
    (h : HasSquareMap q q' φ ψ)
    (hX : mk X₂ = mk X₁) (hX' : mk X₁' = mk X₂')
    (hY : mk Y₂ = mk Y₁) (hY' : mk Y₁' = mk Y₂') :
    HasSquareMap q q' (eqToHom hX ≫ φ ≫ eqToHom hX') (eqToHom hY ≫ ψ ≫ eqToHom hY') := by
  obtain rfl : X₂ = X₁ := HomotopyCategory.objEquiv.symm.injective hX
  obtain rfl : X₁' = X₂' := HomotopyCategory.objEquiv.symm.injective hX'
  obtain rfl : Y₂ = Y₁ := HomotopyCategory.objEquiv.symm.injective hY
  obtain rfl : Y₁' = Y₂' := HomotopyCategory.objEquiv.symm.injective hY'
  simpa using h

/-- In a binary product of quasicategories, two edges represent the same morphism in the homotopy
category iff their two projections do. -/
private theorem homMk_prod_eq_iff {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {x y : (A ⊗ B) _⦋0⦌} {e e' : Edge x y} :
    homMk e = homMk e' ↔
      homMk (e.map (fst A B)) = homMk (e'.map (fst A B)) ∧
      homMk (e.map (snd A B)) = homMk (e'.map (snd A B)) := by
  have : (A ⊗ B).Quasicategory := SSet.quasicategory_of_innerFibration (snd A B)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← SSet.mapHomotopyCategory_map_homMk (fst A B),
        ← SSet.mapHomotopyCategory_map_homMk (fst A B), h]
    · rw [← SSet.mapHomotopyCategory_map_homMk (snd A B),
        ← SSet.mapHomotopyCategory_map_homMk (snd A B), h]
  · rintro ⟨h1, h2⟩
    let y1 : A _⦋0⦌ := (fst A B).app (op ⦋0⦌) y
    let y2 : B _⦋0⦌ := (snd A B).app (op ⦋0⦌) y
    have h1' : homMk (e.map (fst A B)) ≫ homMk (Edge.id y1) = homMk (e'.map (fst A B)) := by
      rw [HomotopyCategory.homMk_id, Category.comp_id]; exact h1
    have h2' : homMk (e.map (snd A B)) ≫ homMk (Edge.id y2) = homMk (e'.map (snd A B)) := by
      rw [HomotopyCategory.homMk_id, Category.comp_id]; exact h2
    obtain ⟨c1⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h1'
    obtain ⟨c2⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h2'
    have hcomp : homMk e ≫ homMk (Edge.id y) = homMk e' :=
      HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (c1.simplex, c2.simplex)
          (Prod.ext c1.d₂ c2.d₂) (Prod.ext c1.d₀ c2.d₀) (Prod.ext c1.d₁ c2.d₁))
    rwa [HomotopyCategory.homMk_id, Category.comp_id] at hcomp

/-- The evaluation `lift ((ihom K).map ev_{x₀}) ((ihom K).map ev_{x₁})` is an inner fibration. -/
private theorem innerFibration_ihom_coherentEval (K D : SSet.{u}) [D.Quasicategory] :
    InnerFibration (lift ((ihom K).map (evalAtVertex SSet.coherentIso.x₀ D))
      ((ihom K).map (evalAtVertex SSet.coherentIso.x₁ D))) := by
  have : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  have : (((ihom K).obj D) ⊗ ((ihom K).obj D)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  have hfac : lift ((ihom K).map (evalAtVertex SSet.coherentIso.x₀ D))
      ((ihom K).map (evalAtVertex SSet.coherentIso.x₁ D)) =
      (functorSwapIso K J D).hom ≫
        lift (evalAtVertex SSet.coherentIso.x₀ ((ihom K).obj D))
          (evalAtVertex SSet.coherentIso.x₁ ((ihom K).obj D)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
        functorSwapIso_hom_evalAtVertex]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
        functorSwapIso_hom_evalAtVertex]
  rw [hfac, SSet.innerFibration_iff]
  have h1 : InnerFibration (functorSwapIso K J D).hom :=
    ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).mp
      (categoricalFibrations.of_isIso _)).1
  have h2 : InnerFibration (lift (evalAtVertex SSet.coherentIso.x₀ ((ihom K).obj D))
      (evalAtVertex SSet.coherentIso.x₁ ((ihom K).obj D))) :=
    ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).mp
      (categoricalFibrations_coherentEval (X := (ihom K).obj D))).1
  rw [SSet.innerFibration_iff] at h1 h2
  exact MorphismProperty.comp_mem _ _ _ h1 h2

/-- Commutative square in a quasicategory yields equal composite paths in the homotopy category. -/
private theorem square_homotopyCategory_comm {E : SSet.{u}} [E.Quasicategory]
    (σ : Q ⟶ E) :
    let eTop : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))
        (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) :=
      Edge.mk (SSet.yonedaEquiv (SSet.ι₀ ≫ σ))
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
              ← Category.assoc, show SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ SSet.ι₀ =
                SSet.const (squareShapeVertex 0 0) from CartesianMonoidalCategory.hom_ext _ _
                  (by simp [SSet.ι₀, SSet.const_comp]; rfl) (by simp [SSet.ι₀, SSet.const_comp]; rfl),
              SSet.const_comp, SSet.yonedaEquiv_const])
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
              ← Category.assoc, show SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ SSet.ι₀ =
                SSet.const (squareShapeVertex 1 0) from CartesianMonoidalCategory.hom_ext _ _
                  (by simp [SSet.ι₀, SSet.const_comp]; rfl) (by simp [SSet.ι₀, SSet.const_comp]; rfl),
              SSet.const_comp, SSet.yonedaEquiv_const])
    let eRight : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))
        (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
      Edge.mk (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫ σ))
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
              ← Category.assoc, show SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
                lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) =
                SSet.const (squareShapeVertex 1 0) from CartesianMonoidalCategory.hom_ext _ _
                  (by simp [SSet.const_comp]; rfl) (by simp [SSet.const_comp]; rfl),
              SSet.const_comp, SSet.yonedaEquiv_const])
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
              ← Category.assoc, show SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
                lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) =
                SSet.const (squareShapeVertex 1 1) from CartesianMonoidalCategory.hom_ext _ _
                  (by simp [SSet.const_comp]; rfl) (by simp [SSet.const_comp]; rfl),
              SSet.const_comp, SSet.yonedaEquiv_const])
    let eLeft : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))
        (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) :=
      Edge.mk (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫ σ))
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
              ← Category.assoc, show SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
                lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) =
                SSet.const (squareShapeVertex 0 0) from CartesianMonoidalCategory.hom_ext _ _
                  (by simp [SSet.const_comp]; rfl) (by simp [SSet.const_comp]; rfl),
              SSet.const_comp, SSet.yonedaEquiv_const])
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
              ← Category.assoc, show SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
                lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) =
                SSet.const (squareShapeVertex 0 1) from CartesianMonoidalCategory.hom_ext _ _
                  (by simp [SSet.const_comp]; rfl) (by simp [SSet.const_comp]; rfl),
              SSet.const_comp, SSet.yonedaEquiv_const])
    let eBot : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))
        (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
      Edge.mk (SSet.yonedaEquiv (SSet.ι₁ ≫ σ))
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
              ← Category.assoc, show SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ SSet.ι₁ =
                SSet.const (squareShapeVertex 0 1) from CartesianMonoidalCategory.hom_ext _ _
                  (by simp [SSet.ι₁, SSet.const_comp]; rfl) (by simp [SSet.ι₁, SSet.const_comp]; rfl),
              SSet.const_comp, SSet.yonedaEquiv_const])
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
              ← Category.assoc, show SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ SSet.ι₁ =
                SSet.const (squareShapeVertex 1 1) from CartesianMonoidalCategory.hom_ext _ _
                  (by simp [SSet.ι₁, SSet.const_comp]; rfl) (by simp [SSet.ι₁, SSet.const_comp]; rfl),
              SSet.const_comp, SSet.yonedaEquiv_const])
    homMk eTop ≫ homMk eRight = homMk eLeft ≫ homMk eBot := by
  intro eTop eRight eLeft eBot
  let f1 : (Δ[2] : SSet.{u}) ⟶ Q :=
    lift (SSet.stdSimplex.σ (1 : Fin 2)) (SSet.stdSimplex.σ (0 : Fin 2))
  let f2 : (Δ[2] : SSet.{u}) ⟶ Q :=
    lift (SSet.stdSimplex.σ (0 : Fin 2)) (SSet.stdSimplex.σ (1 : Fin 2))
  let diag : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))
      (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
    Edge.mk (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) ≫ σ))
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
            ← Category.assoc, show SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
              lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) = SSet.const (squareShapeVertex 0 0) from
                CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.const_comp]; rfl)
                  (by simp [SSet.const_comp]; rfl),
            SSet.const_comp, SSet.yonedaEquiv_const])
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
            ← Category.assoc, show SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
              lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) = SSet.const (squareShapeVertex 1 1) from
                CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.const_comp]; rfl)
                  (by simp [SSet.const_comp]; rfl),
            SSet.const_comp, SSet.yonedaEquiv_const])
  have h1 : homMk eTop ≫ homMk eRight = homMk diag :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv (f1 ≫ σ))
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]; congr 2
          apply CartesianMonoidalCategory.hom_ext <;>
            exact LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl))
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]; congr 2
          apply CartesianMonoidalCategory.hom_ext <;>
            exact LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl))
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]; congr 2
          apply CartesianMonoidalCategory.hom_ext <;>
            exact LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)))
  have h2 : homMk eLeft ≫ homMk eBot = homMk diag :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv (f2 ≫ σ))
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]; congr 2
          apply CartesianMonoidalCategory.hom_ext <;>
            exact LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl))
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]; congr 2
          apply CartesianMonoidalCategory.hom_ext <;>
            exact LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl))
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]; congr 2
          apply CartesianMonoidalCategory.hom_ext <;>
            exact LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)))
  exact h1.trans h2.symm

/-- Two-categorical interchange law in `h(Fun(K, D))`: for `φ : F ⟶ G` and `ψ : Ω₁ ⟶ Ω₂`,
`(φ ▷ Ω₁) ≫ (G ◁ ψ) = (F ◁ ψ) ≫ (φ ▷ Ω₂)`. -/
private theorem natTransWhisker_interchange {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F G : K ⟶ C} {Ω₁ Ω₂ : C ⟶ D}
    (φ : functorHomotopyObj F ⟶ functorHomotopyObj G)
    (ψ : functorHomotopyObj Ω₁ ⟶ functorHomotopyObj Ω₂) :
    natTransWhiskerRight Ω₁ rfl rfl φ ≫ natTransWhiskerLeft G rfl rfl ψ =
      natTransWhiskerLeft F rfl rfl ψ ≫ natTransWhiskerRight Ω₂ rfl rfl φ := by
  have : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  obtain ⟨Hφ, rfl⟩ := exists_natTransHom_eq φ
  obtain ⟨Hψ, rfl⟩ := exists_natTransHom_eq ψ
  let S : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ D := (Hφ.h ▷ Δ[1]) ≫ Hψ.h
  let σ : Q ⟶ (ihom K).obj D := curry ((α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ S)
  have hσ_v (i j : Fin 2) :
      σ.app (op ⦋0⦌) (squareShapeVertex i j) =
        functionSpaceVertexEquiv K D
          ((if i = 0 then F else G) ≫ (if j = 0 then Ω₁ else Ω₂)) := by
    apply (functionSpaceVertexEquiv K D).symm.injective
    rw [Equiv.symm_apply_apply, LocalEquivalences.functionSpaceVertexEquiv_symm_app]
    dsimp only [σ, S]
    rw [uncurry_curry, ← Category.assoc, ← Category.assoc]
    have h1 : lift (𝟙 K) (SSet.const (squareShapeVertex i j)) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv =
        lift (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)))
          (SSet.const (stdSimplex.obj₀Equiv.symm j)) := by
      have hc1 : SSet.const (X := K) (Y := (Δ[1] : SSet.{u}) ⊗ Δ[1]) (squareShapeVertex i j) ≫
          fst (Δ[1] : SSet.{u}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
        rw [SSet.const_comp]; rfl
      have hc2 : SSet.const (X := K) (Y := (Δ[1] : SSet.{u}) ⊗ Δ[1]) (squareShapeVertex i j) ≫
          snd (Δ[1] : SSet.{u}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm j) := by
        rw [SSet.const_comp]; rfl
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [squareShapeVertex]
        · simp only [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_snd,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
          rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, hc1]
      · simp only [Category.assoc, CartesianMonoidalCategory.associator_inv_snd,
          CartesianMonoidalCategory.lift_snd]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, hc2]
    rw [h1]
    have h2 : lift (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)))
        (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ (Hφ.h ▷ Δ[1]) =
        lift (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Hφ.h)
          (SSet.const (stdSimplex.obj₀Equiv.symm j)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h2]
    fin_cases i <;> fin_cases j
    · change lift (SSet.ι₀ ≫ Hφ.h) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ Hψ.h = F ≫ Ω₁
      rw [Hφ.h₀]
      have h3 : lift F (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = F ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
      rw [h3, Category.assoc, Hψ.h₀]
    · change lift (SSet.ι₀ ≫ Hφ.h) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ Hψ.h = F ≫ Ω₂
      rw [Hφ.h₀]
      have h3 : lift F (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = F ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
      rw [h3, Category.assoc, Hψ.h₁]
    · change lift (SSet.ι₁ ≫ Hφ.h) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ Hψ.h = G ≫ Ω₁
      rw [Hφ.h₁]
      have h3 : lift G (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = G ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
      rw [h3, Category.assoc, Hψ.h₀]
    · change lift (SSet.ι₁ ≫ Hφ.h) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ Hψ.h = G ≫ Ω₂
      rw [Hφ.h₁]
      have h3 : lift G (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = G ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
      rw [h3, Category.assoc, Hψ.h₁]
  have hcomm := square_homotopyCategory_comm σ
  have hEdgeEq {f₁ g₁ : K ⟶ D} {v₁ v₂ : ((ihom K).obj D) _⦋0⦌}
      (hv₁ : v₁ = functionSpaceVertexEquiv K D f₁) (hv₂ : v₂ = functionSpaceVertexEquiv K D g₁)
      (e : Edge v₁ v₂) (H : SSet.Homotopy f₁ g₁) (hE : SSet.yonedaEquiv.symm e.edge = curry H.h) :
      homMk e = eqToHom (congrArg mk hv₁) ≫ natTransHom H ≫ eqToHom (congrArg mk hv₂.symm) := by
    subst hv₁ hv₂
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change homMk e = homMk (natTransEdge H)
    congr 1
    exact Edge.ext (SSet.yonedaEquiv.symm.injective (hE.trans (Equiv.symm_apply_apply _ _).symm))
  have hTop : SSet.ι₀ ≫ σ = curry (homotopyPostcomp Ω₁ Hφ).h := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
    have h1 : (K ◁ SSet.ι₀) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
      · simp [SSet.ι₀]
    rw [h1, show S = (Hφ.h ▷ Δ[1]) ≫ Hψ.h from rfl, ← Category.assoc]
    have h2 : SSet.ι₀ ≫ (Hφ.h ▷ Δ[1]) = Hφ.h ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
    rw [h2, Category.assoc, Hψ.h₀]
    rfl
  have hBot : SSet.ι₁ ≫ σ = curry (homotopyPostcomp Ω₂ Hφ).h := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
    have h1 : (K ◁ SSet.ι₁) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
      · simp [SSet.ι₁]
    rw [h1, show S = (Hφ.h ▷ Δ[1]) ≫ Hψ.h from rfl, ← Category.assoc]
    have h2 : SSet.ι₁ ≫ (Hφ.h ▷ Δ[1]) = Hφ.h ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
    rw [h2, Category.assoc, Hψ.h₁]
    rfl
  have hLeft : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫ σ =
      curry (homotopyPrecomp F Hψ).h := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
    have h1 : (K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1])) ≫
        (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv = SSet.ι₀ ▷ Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
      · simp
    rw [h1, show S = (Hφ.h ▷ Δ[1]) ≫ Hψ.h from rfl, ← Category.assoc, ← comp_whiskerRight, Hφ.h₀]
    rfl
  have hRight : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫ σ =
      curry (homotopyPrecomp G Hψ).h := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
    have h1 : (K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) ≫
        (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv = SSet.ι₁ ▷ Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
      · simp
    rw [h1, show S = (Hφ.h ▷ Δ[1]) ≫ Hψ.h from rfl, ← Category.assoc, ← comp_whiskerRight, Hφ.h₁]
    rfl
  dsimp only at hcomm
  rw [hEdgeEq (hσ_v 0 0) (hσ_v 1 0) _ (homotopyPostcomp Ω₁ Hφ) ((Equiv.symm_apply_apply _ _).trans hTop),
    hEdgeEq (hσ_v 1 0) (hσ_v 1 1) _ (homotopyPrecomp G Hψ) ((Equiv.symm_apply_apply _ _).trans hRight),
    hEdgeEq (hσ_v 0 0) (hσ_v 0 1) _ (homotopyPrecomp F Hψ) ((Equiv.symm_apply_apply _ _).trans hLeft),
    hEdgeEq (hσ_v 0 1) (hσ_v 1 1) _ (homotopyPostcomp Ω₂ Hφ) ((Equiv.symm_apply_apply _ _).trans hBot)] at hcomm
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hcomm
  have hcomm' : eqToHom (congrArg mk (hσ_v 0 0)) ≫
      (natTransHom (homotopyPostcomp Ω₁ Hφ) ≫ natTransHom (homotopyPrecomp G Hψ)) ≫
      eqToHom (congrArg mk (hσ_v 1 1).symm) =
      eqToHom (congrArg mk (hσ_v 0 0)) ≫
      (natTransHom (homotopyPrecomp F Hψ) ≫ natTransHom (homotopyPostcomp Ω₂ Hφ)) ≫
      eqToHom (congrArg mk (hσ_v 1 1).symm) := by
    simpa only [Category.assoc] using hcomm
  have hcancel := (cancel_mono (eqToHom (congrArg mk (hσ_v 1 1).symm))).mp
    ((cancel_epi (eqToHom (congrArg mk (hσ_v 0 0)))).mp hcomm')
  rw [← natTransWhiskerRight_natTransHom Ω₁ rfl rfl Hφ (homotopyPostcomp Ω₁ Hφ) rfl,
    ← natTransWhiskerLeft_natTransHom G rfl rfl Hψ (homotopyPrecomp G Hψ) rfl,
    ← natTransWhiskerLeft_natTransHom F rfl rfl Hψ (homotopyPrecomp F Hψ) rfl,
    ← natTransWhiskerRight_natTransHom Ω₂ rfl rfl Hφ (homotopyPostcomp Ω₂ Hφ) rfl] at hcancel
  exact hcancel

/-! ### Part 1: Pointedness, pullbacks, and levelwise equivalence detection in the loop tower -/

private theorem isZero_loopFunctor {D : SSet.{u}} [D.Quasicategory]
    (hD : IsPointed D) (hpD : AdmitsPullbacks D)
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t)
    {z : D _⦋0⦌} (hz : IsZero D z) :
    IsZero D ((loopFunctor t).app (op ⦋0⦌) z) := by
  have hfin : IsFinal D ((loopFunctor t).app (op ⦋0⦌) z) := by
    let c_z : simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ D := SSet.const z
    have hlim_z : IsLimitDiagram c_z :=
      (isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u})) c_z).mpr (by
        rw [SSet.comp_const, SSet.yonedaEquiv_const]; exact hz.2)
    have hlim_Ω := ht.isLimitDiagram_comp hD hpD c_z hlim_z
    simpa only [c_z, SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const] using
      (isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u}))
        (c_z ≫ loopFunctor t)).mp hlim_Ω
  obtain ⟨o, ho⟩ := hD
  obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr hfin).isTerminal_homotopyCategory
  obtain ⟨t₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr ho.2).isTerminal_homotopyCategory
  exact isZero_of_nonempty_iso ho ⟨t₂.uniqueUpToIso t₁⟩

private theorem isPointed_loopTower {D : SSet.{u}} [D.Quasicategory]
    (hD : IsPointed D) (hpD : AdmitsPullbacks D)
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t) :
    IsPointed (AmbientTower.towerHomotopyEqualizer
      (Functor.ofOpSequence (X := fun _ => D) (fun _ => loopFunctor t))) := by
  let Ω := loopFunctor t
  let Y : ℕᵒᵖ ⥤ SSet.{u} := Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)
  let T := AmbientTower.towerHomotopyEqualizer Y
  have : ∀ n, (Y.obj (op n)).Quasicategory := fun _ => inferInstanceAs D.Quasicategory
  have : T.Quasicategory := quasicategory_towerHomotopyEqualizer Y
  obtain ⟨zD, hzD⟩ := hD
  have hlim_empty := ht.limitDiagrams_loopTower (K := ⊥_ SSet.{u}) ⟨zD, hzD⟩ hpD fun p => by
    refine ⟨SSet.const zD, (initialIsInitial (C := SSet.{u})).hom_ext _ _, ?_⟩
    change IsLimitDiagram (SSet.const zD : simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ D)
    rw [isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u})),
      SSet.comp_const, SSet.yonedaEquiv_const]
    exact hzD.2
  obtain ⟨cT, -, hcT_lim⟩ := hlim_empty.1 (initial.to T)
  let cT' : simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ T := cT
  let zT : T _⦋0⦌ := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ≫ cT')
  have hzT_fin : IsFinal T zT :=
    (isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u})) cT').mp hcT_lim
  have hzT_lvl_zero (n : ℕ) :
      IsZero D ((pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
        Pi.π (fun m : ULift.{u} ℕ => Y.obj (op m.down)) ⟨n⟩).app (op ⦋0⦌) zT) := by
    have hlim_n := (hlim_empty.2 cT).mp hcT_lim n
    have hfin_n := (isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u}))
      (cT' ≫ pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
        Pi.π (fun m : ULift.{u} ℕ => Y.obj (op m.down)) ⟨n⟩)).mp hlim_n
    have heq : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ≫
        cT' ≫ pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
        Pi.π (fun m : ULift.{u} ℕ => Y.obj (op m.down)) ⟨n⟩) =
        (pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
        Pi.π (fun m : ULift.{u} ℕ => Y.obj (op m.down)) ⟨n⟩).app (op ⦋0⦌) zT := by
      dsimp only [zT]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rw [heq] at hfin_n
    exact isZero_of_isFinal hzD hfin_n
  have hcol_empty := colimitDiagrams_towerHomotopyEqualizer Y (initial.to T)
    (fun _ p => by
      refine ⟨(simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
        SSet.const zD, (initialIsInitial (C := SSet.{u})).hom_ext _ _, ?_⟩
      exact (isInitial_iff_isColimitDiagram_empty zD).mp hzD.1)
    (fun n c _ hc => by
      have hmap : Y.map (homOfLE (Nat.le_succ n)).op = Ω :=
        Functor.ofOpSequence_map_homOfLE_succ (X := fun _ => D) (fun _ => Ω) n
      rw [hmap]
      let c' : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶ D := c
      let x : D _⦋0⦌ := SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫ c')
      have hc_eq : c' = (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
          SSet.const x := by
        apply (cancel_epi (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).hom).mp
        rw [Iso.hom_inv_id_assoc]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      have hx_init : IsInitial D x := (isInitial_iff_isColimitDiagram_empty x).mpr (hc_eq ▸ hc)
      have hx_zero : IsZero D x := isZero_of_isInitial ⟨zD, hzD⟩ hx_init
      have hΩx_zero : IsZero D (Ω.app (op ⦋0⦌) x) := isZero_loopFunctor ⟨zD, hzD⟩ hpD ht hx_zero
      change IsColimitDiagram (c' ≫ Ω)
      rw [hc_eq, Category.assoc, SSet.const_comp]
      exact (isInitial_iff_isColimitDiagram_empty _).mp hΩx_zero.1)
  have hzT_init : IsInitial T zT := by
    rw [isInitial_iff_isColimitDiagram_empty]
    refine (hcol_empty.2 _ ((initialIsInitial (C := SSet.{u})).hom_ext _ _)).mpr fun n => ?_
    rw [Category.assoc, SSet.const_comp]
    exact (isInitial_iff_isColimitDiagram_empty _).mp (hzT_lvl_zero n).1
  exact ⟨zT, hzT_init, hzT_fin⟩

private theorem admitsPullbacks_loopTower {D : SSet.{u}} [D.Quasicategory]
    (hD : IsPointed D) (hpD : AdmitsPullbacks D)
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t) :
    AdmitsPullbacks (AmbientTower.towerHomotopyEqualizer
      (Functor.ofOpSequence (X := fun _ => D) (fun _ => loopFunctor t))) :=
  (ht.limitDiagrams_loopTower hD hpD hpD).1

private theorem ofOpSequence_obj_eq {D : SSet.{u}} (Ω : D ⟶ D) (n : ℕ) :
    (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)).obj (op n) = D := rfl

private noncomputable def towerProdProj {D : SSet.{u}} (Ω : D ⟶ D) (n : ℕ) :
    AmbientTower.towerProduct (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)) ⟶ D :=
  Pi.π (fun m : ULift.{u} ℕ =>
    (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)).obj (op m.down)) ⟨n⟩ ≫
    eqToHom (ofOpSequence_obj_eq Ω n)

private noncomputable def towerProdLift {D X : SSet.{u}} (Ω : D ⟶ D) (f : ℕ → (X ⟶ D)) :
    X ⟶ AmbientTower.towerProduct (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)) :=
  Pi.lift fun m : ULift.{u} ℕ => f m.down ≫ eqToHom (ofOpSequence_obj_eq Ω m.down).symm

private theorem towerProdLift_comp_proj {D X : SSet.{u}} (Ω : D ⟶ D) (f : ℕ → (X ⟶ D)) (n : ℕ) :
    towerProdLift Ω f ≫ towerProdProj Ω n = f n := by
  dsimp only [towerProdLift, towerProdProj]
  rw [← Category.assoc, Pi.lift_comp_π, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem towerProd_hom_ext {D X : SSet.{u}} (Ω : D ⟶ D)
    {f g : X ⟶ AmbientTower.towerProduct (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω))}
    (h : ∀ n, f ≫ towerProdProj Ω n = g ≫ towerProdProj Ω n) : f = g := by
  apply Pi.hom_ext
  rintro ⟨n⟩
  have hn := h n
  dsimp only [towerProdProj] at hn
  rw [← Category.assoc, ← Category.assoc] at hn
  exact (cancel_mono (eqToHom (ofOpSequence_obj_eq Ω n))).mp hn

private theorem towerShift_comp_proj {D : SSet.{u}} (Ω : D ⟶ D) (n : ℕ) :
    AmbientTower.towerShift (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)) ≫
      towerProdProj Ω n =
    towerProdProj Ω (n + 1) ≫ Ω := by
  let Y := Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)
  have hmap : Y.map (homOfLE (Nat.le_succ n)).op ≫ eqToHom (ofOpSequence_obj_eq Ω n) =
      eqToHom (ofOpSequence_obj_eq Ω (n + 1)) ≫ Ω := by
    have h : Y.map (homOfLE (Nat.le_succ n)).op = Ω :=
      Functor.ofOpSequence_map_homOfLE_succ (X := fun _ => D) (fun _ => Ω) n
    have h1 : Y.map (homOfLE (Nat.le_succ n)).op ≫ eqToHom (ofOpSequence_obj_eq Ω n) =
        Y.map (homOfLE (Nat.le_succ n)).op := Category.comp_id _
    have h2 : eqToHom (ofOpSequence_obj_eq Ω (n + 1)) ≫ Ω = Ω := Category.id_comp _
    exact h1.trans (h.trans h2.symm)
  dsimp only [AmbientTower.towerShift, towerProdProj]
  rw [← Category.assoc, Pi.lift_comp_π, Category.assoc, hmap, ← Category.assoc]

private noncomputable def loopTowerProj {D : SSet.{u}} (Ω : D ⟶ D) (n : ℕ) :
    AmbientTower.towerHomotopyEqualizer (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)) ⟶ D :=
  pullback.fst _ _ ≫ towerProdProj Ω n

private theorem loopTowerProj_eq_pi {D : SSet.{u}} (Ω : D ⟶ D) (n : ℕ) :
    loopTowerProj Ω n =
      pullback.fst (AmbientTower.towerDiagShift (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)))
        (AmbientTower.towerCoherentEval (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω))) ≫
        Pi.π (fun m : ULift.{u} ℕ =>
          (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)).obj (op m.down)) ⟨n⟩ := by
  dsimp only [loopTowerProj, towerProdProj]
  exact congrArg (pullback.fst _ _ ≫ ·) (Category.comp_id _)

private noncomputable def loopTowerIso {D : SSet.{u}} (Ω : D ⟶ D) (n : ℕ) :
    AmbientTower.towerHomotopyEqualizer (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)) ⟶
      (ihom J).obj D :=
  pullback.snd _ _ ≫ (ihom J).map (towerProdProj Ω n)

private theorem loopTowerIso_comp_ev0 {D : SSet.{u}} (Ω : D ⟶ D) (n : ℕ) :
    loopTowerIso Ω n ≫ evalAtVertex SSet.coherentIso.x₀ D = loopTowerProj Ω n := by
  let Y := Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)
  have hcond := congrArg (· ≫ fst _ _ ≫ towerProdProj Ω n)
    (pullback.condition (f := AmbientTower.towerDiagShift Y) (g := AmbientTower.towerCoherentEval Y))
  dsimp only [AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval] at hcond
  rw [Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
    Category.assoc, CartesianMonoidalCategory.lift_fst_assoc] at hcond
  dsimp only [loopTowerIso, loopTowerProj]
  rw [Category.assoc, ihom_map_comp_evalAtVertex]
  exact hcond.symm

private theorem loopTowerIso_comp_ev1 {D : SSet.{u}} (Ω : D ⟶ D) (n : ℕ) :
    loopTowerIso Ω n ≫ evalAtVertex SSet.coherentIso.x₁ D = loopTowerProj Ω (n + 1) ≫ Ω := by
  let Y := Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)
  have hcond := congrArg (· ≫ snd (AmbientTower.towerProduct Y) (AmbientTower.towerProduct Y) ≫ towerProdProj Ω n)
    (pullback.condition (f := AmbientTower.towerDiagShift Y) (g := AmbientTower.towerCoherentEval Y))
  have hd : AmbientTower.towerDiagShift Y ≫ snd (AmbientTower.towerProduct Y) (AmbientTower.towerProduct Y) =
      AmbientTower.towerShift Y := CartesianMonoidalCategory.lift_snd _ _
  have hc : AmbientTower.towerCoherentEval Y ≫ snd (AmbientTower.towerProduct Y) (AmbientTower.towerProduct Y) =
      evalAtVertex SSet.coherentIso.x₁ (AmbientTower.towerProduct Y) := CartesianMonoidalCategory.lift_snd _ _
  rw [Category.assoc, Category.assoc, ← Category.assoc (AmbientTower.towerDiagShift Y), hd,
    towerShift_comp_proj,
    ← Category.assoc (AmbientTower.towerCoherentEval Y), hc] at hcond
  dsimp only [loopTowerIso, loopTowerProj]
  rw [Category.assoc, ihom_map_comp_evalAtVertex, ← hcond, Category.assoc]

private theorem towerEndo_compat {D : SSet.{u}} (Ω : D ⟶ D)
    (g : AmbientTower.towerProduct (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)) ⟶
      AmbientTower.towerProduct (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)))
    (hg : g ≫ AmbientTower.towerShift (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)) =
      AmbientTower.towerShift (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)) ≫ g) :
    (pullback.fst (AmbientTower.towerDiagShift (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)))
      (AmbientTower.towerCoherentEval _) ≫ g) ≫
      AmbientTower.towerDiagShift _ =
    (pullback.snd (AmbientTower.towerDiagShift (Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)))
      (AmbientTower.towerCoherentEval _) ≫ (ihom J).map g) ≫
      AmbientTower.towerCoherentEval _ := by
  let Y := Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)
  apply CartesianMonoidalCategory.hom_ext
  · have hl : (pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫ g) ≫
        AmbientTower.towerDiagShift Y ≫ fst _ _ =
        pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫ g := by
      dsimp only [AmbientTower.towerDiagShift]
      rw [CartesianMonoidalCategory.lift_fst, Category.comp_id]
    have hr : (pullback.snd (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫ (ihom J).map g) ≫
        AmbientTower.towerCoherentEval Y ≫ fst _ _ =
        pullback.snd (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
          evalAtVertex SSet.coherentIso.x₀ _ ≫ g := by
      dsimp only [AmbientTower.towerCoherentEval]
      rw [CartesianMonoidalCategory.lift_fst, Category.assoc, ← ihom_map_comp_evalAtVertex]
    rw [Category.assoc, hl, Category.assoc, hr]
    have hc := congrArg (· ≫ fst _ _ ≫ g)
      (pullback.condition (f := AmbientTower.towerDiagShift Y) (g := AmbientTower.towerCoherentEval Y))
    dsimp only [AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval] at hc
    rw [Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
      Category.assoc, CartesianMonoidalCategory.lift_fst_assoc] at hc
    exact hc
  · have hl : (pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫ g) ≫
        AmbientTower.towerDiagShift Y ≫ snd _ _ =
        pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
          AmbientTower.towerShift Y ≫ g := by
      dsimp only [AmbientTower.towerDiagShift]
      rw [CartesianMonoidalCategory.lift_snd, Category.assoc, hg]
    have hr : (pullback.snd (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫ (ihom J).map g) ≫
        AmbientTower.towerCoherentEval Y ≫ snd _ _ =
        pullback.snd (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
          evalAtVertex SSet.coherentIso.x₁ _ ≫ g := by
      dsimp only [AmbientTower.towerCoherentEval]
      rw [CartesianMonoidalCategory.lift_snd, Category.assoc, ← ihom_map_comp_evalAtVertex]
    rw [Category.assoc, hl, Category.assoc, hr]
    have hc := congrArg (· ≫ snd _ _ ≫ g)
      (pullback.condition (f := AmbientTower.towerDiagShift Y) (g := AmbientTower.towerCoherentEval Y))
    dsimp only [AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval] at hc
    rw [Category.assoc, CartesianMonoidalCategory.lift_snd_assoc,
      Category.assoc, CartesianMonoidalCategory.lift_snd_assoc] at hc
    exact hc

private theorem isLimitDiagram_stdSimplexZero_iff {X : SSet.{u}} [X.Quasicategory]
    (w : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLimitDiagram (((simplicialJoinStdIso.{u} 0 0).hom ≫ w : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ X) :
      simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ X) ↔ IsEquivalenceEdge w := by
  constructor
  · intro hlim
    have hiso := isIso_homMk_of_isLimitDiagram_stdSimplexZero
      ((simplicialJoinStdIso.{u} 0 0).hom ≫ w) hlim
    have heq : (simplicialJoinStdIso.{u} 0 0).inv ≫ (simplicialJoinStdIso.{u} 0 0).hom ≫ w = w :=
      Iso.inv_hom_id_assoc _ _
    exact heq ▸ hiso
  · intro heq
    refine isLimitDiagram_of_forall_isEquivalenceEdge
      (HigherToposTheory.isWeaklyContractible_stdSimplex ⦋0⦌) _ fun ε => ?_
    change IsEquivalenceEdge ((ε ≫ (simplicialJoinStdIso.{u} 0 0).hom) ≫ w)
    let g : (Δ[1] : SSet.{u}) ⟶ Δ[1] := ε ≫ (simplicialJoinStdIso.{u} 0 0).hom
    obtain ⟨a, ha_def⟩ : ∃ a : Fin 2, a = stdSimplex.obj₀Equiv (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
      ⟨_, rfl⟩
    obtain ⟨b, hb_def⟩ : ∃ b : Fin 2, b = stdSimplex.obj₀Equiv (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
      ⟨_, rfl⟩
    have hle : a ≤ b := by
      let φ : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)
      have ha : a = φ.toOrderHom 0 := by
        rw [ha_def]; dsimp only [φ]
        rw [← SSet.yonedaEquiv_const (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)),
          ← SSet.const_comp, ← SSet.stdSimplex.δ_one_eq_const,
          SSet.stdSimplex.yonedaEquiv_δ_comp]
        rfl
      have hb : b = φ.toOrderHom 1 := by
        rw [hb_def]; dsimp only [φ]
        rw [← SSet.yonedaEquiv_const (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)),
          ← SSet.const_comp, ← SSet.stdSimplex.δ_zero_eq_const,
          SSet.stdSimplex.yonedaEquiv_δ_comp]
        rfl
      rw [ha, hb]
      exact φ.toOrderHom.monotone (by decide)
    have hg0 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm a := by
      rw [ha_def, Equiv.symm_apply_apply]
    have hg1 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.obj₀Equiv.symm b := by
      rw [hb_def, Equiv.symm_apply_apply]
    fin_cases a <;> fin_cases b
    · have hg_const : g = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
        LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by
            fin_cases j
            · exact hg0
            · exact hg1)
      change IsEquivalenceEdge (g ≫ w)
      rw [hg_const, SSet.const_comp]
      exact HigherToposTheory.UniversalToposSheafMorphisms.isEquivalenceEdge_const _
    · have hg_id : g = 𝟙 (Δ[1] : SSet.{u}) :=
        LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by
            fin_cases j
            · exact hg0
            · exact hg1)
      change IsEquivalenceEdge (g ≫ w)
      rw [hg_id, Category.id_comp]
      exact heq
    · exact absurd hle (by decide)
    · have hg_const : g = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
        LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by
            fin_cases j
            · exact hg0
            · exact hg1)
      change IsEquivalenceEdge (g ≫ w)
      rw [hg_const, SSet.const_comp]
      exact HigherToposTheory.UniversalToposSheafMorphisms.isEquivalenceEdge_const _

private theorem isEquivalenceEdge_loopTower_iff {D : SSet.{u}} [D.Quasicategory]
    (hD : IsPointed D) (hpD : AdmitsPullbacks D)
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t)
    (w : (Δ[1] : SSet.{u}) ⟶ AmbientTower.towerHomotopyEqualizer
      (Functor.ofOpSequence (X := fun _ => D) (fun _ => loopFunctor t))) :
    IsEquivalenceEdge w ↔
      ∀ n : ℕ, IsEquivalenceEdge (w ≫ loopTowerProj (loopFunctor t) n) := by
  let Y := Functor.ofOpSequence (X := fun _ => D) (fun _ => loopFunctor t)
  have : ∀ n, (Y.obj (op n)).Quasicategory := fun _ => inferInstanceAs D.Quasicategory
  have : (AmbientTower.towerHomotopyEqualizer Y).Quasicategory := quasicategory_towerHomotopyEqualizer Y
  have hl0 : ∀ p : (Δ[0] : SSet.{u}) ⟶ D, ∃ c : simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ D,
      simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) ≫ c = p ∧ IsLimitDiagram c := by
    intro p
    let d : D _⦋0⦌ := SSet.yonedaEquiv p
    refine ⟨((simplicialJoinStdIso.{u} 0 0).hom ≫ SSet.const d :
        simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D), ?_, ?_⟩
    · apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv ((simplicialLeftConeDiagram.app Δ[0] ≫
        (simplicialJoinStdIso.{u} 0 0).hom) ≫ SSet.const d) = _
      rw [SSet.comp_const, SSet.yonedaEquiv_const]
    · rw [isLimitDiagram_stdSimplexZero_iff]
      exact HigherToposTheory.UniversalToposSheafMorphisms.isEquivalenceEdge_const d
  rw [← isLimitDiagram_stdSimplexZero_iff w]
  have hlim_iff := (ht.limitDiagrams_loopTower hD hpD hl0).2
    (((simplicialJoinStdIso.{u} 0 0).hom ≫ w : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ _) :
      simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ _)
  rw [hlim_iff]
  refine forall_congr' fun n => ?_
  rw [loopTowerProj_eq_pi (loopFunctor t) n]
  change IsLimitDiagram (((simplicialJoinStdIso.{u} 0 0).hom ≫ w) ≫ _) ↔ _
  rw [Category.assoc, isLimitDiagram_stdSimplexZero_iff]
  rfl

/-! ### Part 2: Lifting compatible families of homotopies into the loop tower -/

private noncomputable def coherentHomotopy {K D : SSet.{u}} (k : K ⟶ (ihom J).obj D) :
    SSet.Homotopy (k ≫ evalAtVertex SSet.coherentIso.x₀ D)
      (k ≫ evalAtVertex SSet.coherentIso.x₁ D) where
  h := (β_ K (Δ[1] : SSet.{u})).hom ≫ (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ K) ≫
    uncurry k
  h₀ := by
    rw [← Category.assoc, ← Category.assoc]
    have h1 : SSet.ι₀ ≫ (β_ K (Δ[1] : SSet.{u})).hom ≫
        (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ K) =
        lift (SSet.const SSet.coherentIso.x₀) (𝟙 K) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀, SSet.const_comp]; rfl
      · simp [SSet.ι₀]
    rw [Category.assoc SSet.ι₀, h1, ← comp_evalAtVertex]; rfl
  h₁ := by
    rw [← Category.assoc, ← Category.assoc]
    have h1 : SSet.ι₁ ≫ (β_ K (Δ[1] : SSet.{u})).hom ≫
        (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ K) =
        lift (SSet.const SSet.coherentIso.x₁) (𝟙 K) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁, SSet.const_comp]; rfl
      · simp [SSet.ι₁]
    rw [Category.assoc SSet.ι₁, h1, ← comp_evalAtVertex]; rfl
  rel := ((Subcomplex.isInitialBot (X := K)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

private theorem isIso_natTransHom_coherentHomotopy {K D : SSet.{u}} [D.Quasicategory]
    (k : K ⟶ (ihom J).obj D) : IsIso (natTransHom (coherentHomotopy k)) := by
  have : (J : SSet.{u}).KanComplex := HigherToposTheory.coherentIso_kanComplex
  have : (J : SSet.{u}).Quasicategory := inferInstance
  have : IsGroupoid (J : SSet.{u}).HomotopyCategory := HigherToposTheory.homotopyCategory_isGroupoid_of_kanComplex
  rw [isIso_iff_isIso_natTransComponent]
  intro v
  rw [natTransComponent_natTransHom]
  let g : J ⟶ D := (functionSpaceVertexEquiv J D).symm (k.app (op ⦋0⦌) v)
  let fwd : Edge (SSet.coherentIso.x₀.{u}) (SSet.coherentIso.x₁.{u}) :=
    Edge.mk (SSet.yonedaEquiv HigherToposTheory.CoherentIsomorphismGluing.forwardEdge)
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
  have hfwd_iso : IsIso (homMk fwd) := IsGroupoid.all_isIso _
  have hmap_iso : IsIso (homMk (fwd.map g)) := by
    rw [← SSet.mapHomotopyCategory_map_homMk g fwd]
    exact Functor.map_isIso _ _
  have hsrc : g.app (op ⦋0⦌) SSet.coherentIso.x₀ =
      (k ≫ evalAtVertex SSet.coherentIso.x₀ D).app (op ⦋0⦌) v := by
    dsimp only [g]
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]; rfl
  have htgt : g.app (op ⦋0⦌) SSet.coherentIso.x₁ =
      (k ≫ evalAtVertex SSet.coherentIso.x₁ D).app (op ⦋0⦌) v := by
    dsimp only [g]
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]; rfl
  have hedge : (homEdge (coherentHomotopy k) v).edge = (fwd.map g).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SliceClassification.homEdge_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change lift (SSet.const v) (𝟙 Δ[1]) ≫ (coherentHomotopy k).h =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv HigherToposTheory.CoherentIsomorphismGluing.forwardEdge) ≫ g
    rw [Equiv.symm_apply_apply]
    dsimp only [g, coherentHomotopy]
    rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  have heq : homMk (homEdge (coherentHomotopy k) v) =
      eqToHom (congrArg mk hsrc.symm) ≫ homMk (fwd.map g) ≫ eqToHom (congrArg mk htgt) := by
    have haux : ∀ {x₁ x₂ y₁ y₂ : D _⦋0⦌} (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂)
        (hx : x₁ = x₂) (hy : y₁ = y₂), e₁.edge = e₂.edge →
        homMk e₁ = eqToHom (congrArg mk hx) ≫ homMk e₂ ≫ eqToHom (congrArg mk hy.symm) := by
      rintro x₁ _ y₁ _ e₁ e₂ rfl rfl he
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact congrArg homMk (Edge.ext he)
    exact haux _ _ hsrc.symm htgt.symm hedge
  rw [heq]
  have : IsIso (homMk (fwd.map g)) := hmap_iso
  exact IsIso.comp_isIso

/-- Naturality of `coherentHomotopy` along any morphism `w : mk k₁ ⟶ mk k₂` in `h(Fun(K, Fun(J, D)))`. -/
private theorem coherentHomotopy_naturality {K D : SSet.{u}} [D.Quasicategory]
    {k₁ k₂ : K ⟶ (ihom J).obj D} (w : functorHomotopyObj k₁ ⟶ functorHomotopyObj k₂) :
    natTransWhiskerRight (evalAtVertex SSet.coherentIso.x₀ D) rfl rfl w ≫
        natTransHom (coherentHomotopy k₂) =
      natTransHom (coherentHomotopy k₁) ≫
        natTransWhiskerRight (evalAtVertex SSet.coherentIso.x₁ D) rfl rfl w := by
  have : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  have : ((ihom J).obj D).Quasicategory := functorSimplicialSet_quasicategory J D
  obtain ⟨Hw, rfl⟩ := exists_natTransHom_eq w
  let S : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ D :=
    (α_ K (Δ[1] : SSet.{u}) Δ[1]).hom ≫
    (K ◁ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
    (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
    ((β_ K (Δ[1] : SSet.{u})).hom ▷ Δ[1]) ≫
    (α_ (Δ[1] : SSet.{u}) K Δ[1]).hom ≫
    (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ (K ⊗ Δ[1])) ≫
    (J ◁ Hw.h) ≫ uncurry (𝟙 ((ihom J).obj D))
  let σ : Q ⟶ (ihom K).obj D := curry ((α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ S)
  have hσ_v (i j : Fin 2) :
      σ.app (op ⦋0⦌) (squareShapeVertex i j) =
        functionSpaceVertexEquiv K D
          ((if i = 0 then k₁ else k₂) ≫
            evalAtVertex (if j = 0 then SSet.coherentIso.x₀ else SSet.coherentIso.x₁) D) := by
    apply (functionSpaceVertexEquiv K D).symm.injective
    rw [Equiv.symm_apply_apply, LocalEquivalences.functionSpaceVertexEquiv_symm_app]
    dsimp only [σ, S]
    rw [uncurry_curry]
    have hpre : lift (𝟙 K) (SSet.const (squareShapeVertex i j)) ≫
        (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
        (α_ K (Δ[1] : SSet.{u}) Δ[1]).hom ≫
        (K ◁ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
        (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
        ((β_ K (Δ[1] : SSet.{u})).hom ▷ Δ[1]) ≫
        (α_ (Δ[1] : SSet.{u}) K Δ[1]).hom ≫
        (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ (K ⊗ Δ[1])) =
        lift (SSet.const (if j = 0 then SSet.coherentIso.x₀ else SSet.coherentIso.x₁))
          (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i))) := by
      apply CartesianMonoidalCategory.hom_ext
      · fin_cases j <;> simp [squareShapeVertex] <;> rfl
      · apply CartesianMonoidalCategory.hom_ext
        · simp [squareShapeVertex]
        · have hc1 : SSet.const (X := K) (Y := (Δ[1] : SSet.{u}) ⊗ Δ[1]) (squareShapeVertex i j) ≫
              fst (Δ[1] : SSet.{u}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
            rw [SSet.const_comp]; rfl
          simp only [Category.assoc, Iso.inv_hom_id_assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.associator_hom_snd_snd, CartesianMonoidalCategory.associator_inv_snd,
            CartesianMonoidalCategory.whiskerLeft_snd_assoc, CartesianMonoidalCategory.braiding_hom_snd,
            CartesianMonoidalCategory.lift_snd]
          rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, hc1]
    calc lift (𝟙 K) (SSet.const (squareShapeVertex i j)) ≫
          (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ _
        = (lift (𝟙 K) (SSet.const (squareShapeVertex i j)) ≫
            (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
            (α_ K (Δ[1] : SSet.{u}) Δ[1]).hom ≫
            (K ◁ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
            (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
            ((β_ K (Δ[1] : SSet.{u})).hom ▷ Δ[1]) ≫
            (α_ (Δ[1] : SSet.{u}) K Δ[1]).hom ≫
            (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ (K ⊗ Δ[1]))) ≫
          (J ◁ Hw.h) ≫ uncurry (𝟙 ((ihom J).obj D)) := by simp only [Category.assoc]
      _ = lift (SSet.const (if j = 0 then SSet.coherentIso.x₀ else SSet.coherentIso.x₁))
            (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Hw.h) ≫
          uncurry (𝟙 ((ihom J).obj D)) := by
            rw [hpre, ← Category.assoc]
            refine congrArg (· ≫ _) ?_
            apply CartesianMonoidalCategory.hom_ext <;> simp
      _ = (if i = 0 then k₁ else k₂) ≫
            evalAtVertex (if j = 0 then SSet.coherentIso.x₀ else SSet.coherentIso.x₁) D := by
            have hface : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Hw.h =
                (if i = 0 then k₁ else k₂) := by
              fin_cases i
              · exact Hw.h₀
              · exact Hw.h₁
            rw [hface]
            have hfac : lift (SSet.const (if j = 0 then SSet.coherentIso.x₀ else SSet.coherentIso.x₁))
                (if i = 0 then k₁ else k₂) =
                (if i = 0 then k₁ else k₂) ≫
                  lift (SSet.const (if j = 0 then SSet.coherentIso.x₀ else SSet.coherentIso.x₁)) (𝟙 _) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
            rw [hfac, Category.assoc, ← comp_evalAtVertex, Category.id_comp]
  have hcomm := square_homotopyCategory_comm σ
  have hEdgeEq {f₁ g₁ : K ⟶ D} {v₁ v₂ : ((ihom K).obj D) _⦋0⦌}
      (hv₁ : v₁ = functionSpaceVertexEquiv K D f₁) (hv₂ : v₂ = functionSpaceVertexEquiv K D g₁)
      (e : Edge v₁ v₂) (H : SSet.Homotopy f₁ g₁) (hE : SSet.yonedaEquiv.symm e.edge = curry H.h) :
      homMk e = eqToHom (congrArg mk hv₁) ≫ natTransHom H ≫ eqToHom (congrArg mk hv₂.symm) := by
    subst hv₁ hv₂
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change homMk e = homMk (natTransEdge H)
    congr 1
    exact Edge.ext (SSet.yonedaEquiv.symm.injective (hE.trans (Equiv.symm_apply_apply _ _).symm))
  have hTop : SSet.ι₀ ≫ σ = curry (homotopyPostcomp (evalAtVertex SSet.coherentIso.x₀ D) Hw).h := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    dsimp only [S]
    have h1 : (K ◁ SSet.ι₀) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
        (α_ K (Δ[1] : SSet.{u}) Δ[1]).hom ≫ (K ◁ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
        (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ ((β_ K (Δ[1] : SSet.{u})).hom ▷ Δ[1]) ≫
        (α_ (Δ[1] : SSet.{u}) K Δ[1]).hom ≫
        (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ (K ⊗ Δ[1])) =
        lift (SSet.const SSet.coherentIso.x₀) (𝟙 (K ⊗ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀, SSet.const_comp]; rfl
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    calc (K ◁ SSet.ι₀) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ _
        = ((K ◁ SSet.ι₀) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
            (α_ K (Δ[1] : SSet.{u}) Δ[1]).hom ≫ (K ◁ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
            (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ ((β_ K (Δ[1] : SSet.{u})).hom ▷ Δ[1]) ≫
            (α_ (Δ[1] : SSet.{u}) K Δ[1]).hom ≫
            (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ (K ⊗ Δ[1]))) ≫
          (J ◁ Hw.h) ≫ uncurry (𝟙 ((ihom J).obj D)) := by simp only [Category.assoc]
      _ = lift (SSet.const SSet.coherentIso.x₀) Hw.h ≫ uncurry (𝟙 ((ihom J).obj D)) := by
            rw [h1, ← Category.assoc]; refine congrArg (· ≫ _) ?_; apply CartesianMonoidalCategory.hom_ext <;> simp
      _ = (homotopyPostcomp (evalAtVertex SSet.coherentIso.x₀ D) Hw).h := by
            have hfac : lift (SSet.const SSet.coherentIso.x₀) Hw.h =
                Hw.h ≫ lift (SSet.const SSet.coherentIso.x₀) (𝟙 _) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
            rw [hfac, Category.assoc, ← comp_evalAtVertex, Category.id_comp]; rfl
  have hBot : SSet.ι₁ ≫ σ = curry (homotopyPostcomp (evalAtVertex SSet.coherentIso.x₁ D) Hw).h := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    dsimp only [S]
    have h1 : (K ◁ SSet.ι₁) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
        (α_ K (Δ[1] : SSet.{u}) Δ[1]).hom ≫ (K ◁ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
        (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ ((β_ K (Δ[1] : SSet.{u})).hom ▷ Δ[1]) ≫
        (α_ (Δ[1] : SSet.{u}) K Δ[1]).hom ≫
        (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ (K ⊗ Δ[1])) =
        lift (SSet.const SSet.coherentIso.x₁) (𝟙 (K ⊗ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁, SSet.const_comp]; rfl
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    calc (K ◁ SSet.ι₁) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ _
        = ((K ◁ SSet.ι₁) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
            (α_ K (Δ[1] : SSet.{u}) Δ[1]).hom ≫ (K ◁ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
            (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ ((β_ K (Δ[1] : SSet.{u})).hom ▷ Δ[1]) ≫
            (α_ (Δ[1] : SSet.{u}) K Δ[1]).hom ≫
            (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ (K ⊗ Δ[1]))) ≫
          (J ◁ Hw.h) ≫ uncurry (𝟙 ((ihom J).obj D)) := by simp only [Category.assoc]
      _ = lift (SSet.const SSet.coherentIso.x₁) Hw.h ≫ uncurry (𝟙 ((ihom J).obj D)) := by
            rw [h1, ← Category.assoc]; refine congrArg (· ≫ _) ?_; apply CartesianMonoidalCategory.hom_ext <;> simp
      _ = (homotopyPostcomp (evalAtVertex SSet.coherentIso.x₁ D) Hw).h := by
            have hfac : lift (SSet.const SSet.coherentIso.x₁) Hw.h =
                Hw.h ≫ lift (SSet.const SSet.coherentIso.x₁) (𝟙 _) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
            rw [hfac, Category.assoc, ← comp_evalAtVertex, Category.id_comp]; rfl
  have hLeft : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫ σ =
      curry (coherentHomotopy k₁).h := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    dsimp only [S, coherentHomotopy]
    have h1 : (K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1])) ≫
        (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).hom ≫
        (K ◁ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
        ((β_ K (Δ[1] : SSet.{u})).hom ▷ Δ[1]) ≫ (α_ (Δ[1] : SSet.{u}) K Δ[1]).hom ≫
        (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ (K ⊗ Δ[1])) =
        (β_ K (Δ[1] : SSet.{u})).hom ≫
        (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ K) ≫ (J ◁ SSet.ι₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    calc (K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1])) ≫
          (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ _
        = ((K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1])) ≫
            (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).hom ≫
            (K ◁ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
            ((β_ K (Δ[1] : SSet.{u})).hom ▷ Δ[1]) ≫ (α_ (Δ[1] : SSet.{u}) K Δ[1]).hom ≫
            (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ (K ⊗ Δ[1]))) ≫
          (J ◁ Hw.h) ≫ uncurry (𝟙 ((ihom J).obj D)) := by simp only [Category.assoc]
      _ = (β_ K (Δ[1] : SSet.{u})).hom ≫
            (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ K) ≫
            (J ◁ k₁) ≫ uncurry (𝟙 ((ihom J).obj D)) := by
            rw [h1, Category.assoc, Category.assoc, ← Category.assoc (J ◁ SSet.ι₀),
              ← whiskerLeft_comp, Hw.h₀]
      _ = (β_ K (Δ[1] : SSet.{u})).hom ≫
            (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ K) ≫ uncurry k₁ := by
            rw [← uncurry_natural_left, Category.comp_id]
  have hRight : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫ σ =
      curry (coherentHomotopy k₂).h := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    dsimp only [S, coherentHomotopy]
    have h1 : (K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) ≫
        (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).hom ≫
        (K ◁ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
        ((β_ K (Δ[1] : SSet.{u})).hom ▷ Δ[1]) ≫ (α_ (Δ[1] : SSet.{u}) K Δ[1]).hom ≫
        (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ (K ⊗ Δ[1])) =
        (β_ K (Δ[1] : SSet.{u})).hom ≫
        (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ K) ≫ (J ◁ SSet.ι₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    calc (K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) ≫
          (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ _
        = ((K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) ≫
            (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).hom ≫
            (K ◁ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫ (α_ K (Δ[1] : SSet.{u}) Δ[1]).inv ≫
            ((β_ K (Δ[1] : SSet.{u})).hom ▷ Δ[1]) ≫ (α_ (Δ[1] : SSet.{u}) K Δ[1]).hom ≫
            (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ (K ⊗ Δ[1]))) ≫
          (J ◁ Hw.h) ≫ uncurry (𝟙 ((ihom J).obj D)) := by simp only [Category.assoc]
      _ = (β_ K (Δ[1] : SSet.{u})).hom ≫
            (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ K) ≫
            (J ◁ k₂) ≫ uncurry (𝟙 ((ihom J).obj D)) := by
            rw [h1, Category.assoc, Category.assoc, ← Category.assoc (J ◁ SSet.ι₁),
              ← whiskerLeft_comp, Hw.h₁]
      _ = (β_ K (Δ[1] : SSet.{u})).hom ≫
            (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ K) ≫ uncurry k₂ := by
            rw [← uncurry_natural_left, Category.comp_id]
  dsimp only at hcomm
  rw [hEdgeEq (hσ_v 0 0) (hσ_v 1 0) _ (homotopyPostcomp (evalAtVertex SSet.coherentIso.x₀ D) Hw)
      ((Equiv.symm_apply_apply _ _).trans hTop),
    hEdgeEq (hσ_v 1 0) (hσ_v 1 1) _ (coherentHomotopy k₂)
      ((Equiv.symm_apply_apply _ _).trans hRight),
    hEdgeEq (hσ_v 0 0) (hσ_v 0 1) _ (coherentHomotopy k₁)
      ((Equiv.symm_apply_apply _ _).trans hLeft),
    hEdgeEq (hσ_v 0 1) (hσ_v 1 1) _ (homotopyPostcomp (evalAtVertex SSet.coherentIso.x₁ D) Hw)
      ((Equiv.symm_apply_apply _ _).trans hBot)] at hcomm
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hcomm
  have hcomm' : eqToHom (congrArg mk (hσ_v 0 0)) ≫
      (natTransHom (homotopyPostcomp (evalAtVertex SSet.coherentIso.x₀ D) Hw) ≫
        natTransHom (coherentHomotopy k₂)) ≫
      eqToHom (congrArg mk (hσ_v 1 1).symm) =
      eqToHom (congrArg mk (hσ_v 0 0)) ≫
      (natTransHom (coherentHomotopy k₁) ≫
        natTransHom (homotopyPostcomp (evalAtVertex SSet.coherentIso.x₁ D) Hw)) ≫
      eqToHom (congrArg mk (hσ_v 1 1).symm) := by
    simpa only [Category.assoc] using hcomm
  have hcancel := (cancel_mono (eqToHom (congrArg mk (hσ_v 1 1).symm))).mp
    ((cancel_epi (eqToHom (congrArg mk (hσ_v 0 0)))).mp hcomm')
  rw [← natTransWhiskerRight_natTransHom (evalAtVertex SSet.coherentIso.x₀ D) rfl rfl Hw _ rfl,
    ← natTransWhiskerRight_natTransHom (evalAtVertex SSet.coherentIso.x₁ D) rfl rfl Hw _ rfl] at hcancel
  exact hcancel

private theorem isIso_natTransHom_homotopyCast {K D : SSet.{u}} [D.Quasicategory]
    {f f' g g' : K ⟶ D} (hf : f = f') (hg : g = g') (H : SSet.Homotopy f g)
    [IsIso (natTransHom H)] :
    IsIso (natTransHom (homotopyCast hf hg H)) := by
  subst hf hg
  change IsIso (natTransHom H)
  infer_instance

private theorem natTransHom_homotopyCast {K D : SSet.{u}} [D.Quasicategory]
    {f f' g g' : K ⟶ D} (hf : f = f') (hg : g = g') (H : SSet.Homotopy f g) :
    natTransHom (homotopyCast hf hg H) =
      eqToHom (congrArg functorHomotopyObj hf.symm) ≫ natTransHom H ≫
        eqToHom (congrArg functorHomotopyObj hg) := by
  subst hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem coherentHomotopy_precomp_h {K T D : SSet.{u}}
    (F : K ⟶ T) (α : T ⟶ (ihom J).obj D) :
    (F ▷ Δ[1]) ≫ (coherentHomotopy α).h = (coherentHomotopy (F ≫ α)).h := by
  dsimp only [coherentHomotopy]
  have h1' : (F ▷ Δ[1]) ≫ (β_ T (Δ[1] : SSet.{u})).hom = (β_ K (Δ[1] : SSet.{u})).hom ≫ (Δ[1] ◁ F) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h2' : (Δ[1] ◁ F) ≫ (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ T) =
      (HigherToposTheory.CoherentIsomorphismGluing.forwardEdge ▷ K) ≫ (J ◁ F) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, h1', Category.assoc, ← Category.assoc (Δ[1] ◁ F), h2',
    Category.assoc, ← uncurry_natural_left]

private theorem exists_lift_evalAtVertex_x₀ {K D : SSet.{u}} [D.Quasicategory]
    {α₁ α₂ : K ⟶ (ihom J).obj D} {f₁ f₂ : K ⟶ D}
    (hf₁ : α₁ ≫ evalAtVertex SSet.coherentIso.x₀ D = f₁)
    (hf₂ : α₂ ≫ evalAtVertex SSet.coherentIso.x₀ D = f₂)
    (u : functorHomotopyObj f₁ ⟶ functorHomotopyObj f₂) :
    ∃ w : functorHomotopyObj α₁ ⟶ functorHomotopyObj α₂,
      natTransWhiskerRight (evalAtVertex SSet.coherentIso.x₀ D) hf₁ hf₂ w = u := by
  have : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  have : ((ihom J).obj D).Quasicategory := functorSimplicialSet_quasicategory J D
  have : ((ihom K).obj ((ihom J).obj D)).Quasicategory :=
    functorSimplicialSet_quasicategory K ((ihom J).obj D)
  have hce_K : categoricalEquivalences ((ihom K).map (evalAtVertex SSet.coherentIso.x₀ D)) := by
    rw [← functorSwapIso_hom_evalAtVertex K J D SSet.coherentIso.x₀]
    exact MorphismProperty.comp_mem _ _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalence_of_rlp_monomorphisms
        (AssociatedRelativeOvercategory.coherentEvaluation_rlp ((ihom K).obj D) SSet.coherentIso.x₀))
  have hev₀_eq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hce_K
  obtain ⟨p, q, hwr⟩ := natTransWhiskerRight_eq (evalAtVertex SSet.coherentIso.x₀ D)
    (f := α₁) (g := α₂) hf₁ hf₂
  have hff := hev₀_eq.isEquivalence_mapHomotopyCategory
  let : (mapHomotopyCategory ((ihom K).map (evalAtVertex SSet.coherentIso.x₀ D))).Full := hff.full
  obtain ⟨w, hw⟩ := (mapHomotopyCategory ((ihom K).map (evalAtVertex SSet.coherentIso.x₀ D))).map_surjective
    (eqToHom p.symm ≫ u ≫ eqToHom q.symm)
  refine ⟨w, ?_⟩
  rw [hwr]
  dsimp only
  rw [hw]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem hasSquareMap_map_cast {C C' : SSet.{u}} (F : C ⟶ C')
    {q₁ q₂ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    {r₁ r₂ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C') _⦋0⦌}
    {X₁ X₂ Y₁ Y₂ : C _⦋0⦌} {X₁' X₂' Y₁' Y₂' : C' _⦋0⦌}
    {φ : mk X₁ ⟶ mk X₂} {ψ : mk Y₁ ⟶ mk Y₂}
    (h : HasSquareMap q₁ q₂ φ ψ)
    (hr₁ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F).app (op ⦋0⦌) q₁ = r₁)
    (hr₂ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F).app (op ⦋0⦌) q₂ = r₂)
    (hX₁ : mk X₁' = (mapHomotopyCategory F).obj (mk X₁))
    (hX₂ : (mapHomotopyCategory F).obj (mk X₂) = mk X₂')
    (hY₁ : mk Y₁' = (mapHomotopyCategory F).obj (mk Y₁))
    (hY₂ : (mapHomotopyCategory F).obj (mk Y₂) = mk Y₂') :
    HasSquareMap r₁ r₂
      (eqToHom hX₁ ≫ (mapHomotopyCategory F).map φ ≫ eqToHom hX₂)
      (eqToHom hY₁ ≫ (mapHomotopyCategory F).map ψ ≫ eqToHom hY₂) := by
  subst hr₁ hr₂
  have hx1 : X₁' = F.app (op ⦋0⦌) X₁ := HomotopyCategory.objEquiv.symm.injective hX₁
  have hx2 : F.app (op ⦋0⦌) X₂ = X₂' := HomotopyCategory.objEquiv.symm.injective hX₂
  have hy1 : Y₁' = F.app (op ⦋0⦌) Y₁ := HomotopyCategory.objEquiv.symm.injective hY₁
  have hy2 : F.app (op ⦋0⦌) Y₂ = Y₂' := HomotopyCategory.objEquiv.symm.injective hY₂
  subst hx1 hx2 hy1 hy2
  have hφ : (eqToHom hX₁ ≫ (mapHomotopyCategory F).map φ ≫ eqToHom hX₂ :
      (mapHomotopyCategory F).obj (mk X₁) ⟶ (mapHomotopyCategory F).obj (mk X₂)) =
      (mapHomotopyCategory F).map φ := by
    change 𝟙 _ ≫ (mapHomotopyCategory F).map φ ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  have hψ : (eqToHom hY₁ ≫ (mapHomotopyCategory F).map ψ ≫ eqToHom hY₂ :
      (mapHomotopyCategory F).obj (mk Y₁) ⟶ (mapHomotopyCategory F).obj (mk Y₂)) =
      (mapHomotopyCategory F).map ψ := by
    change 𝟙 _ ≫ (mapHomotopyCategory F).map ψ ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  change HasSquareMap _ _
    (eqToHom hX₁ ≫ (mapHomotopyCategory F).map φ ≫ eqToHom hX₂ :
      (mapHomotopyCategory F).obj (mk X₁) ⟶ (mapHomotopyCategory F).obj (mk X₂))
    (eqToHom hY₁ ≫ (mapHomotopyCategory F).map ψ ≫ eqToHom hY₂ :
      (mapHomotopyCategory F).obj (mk Y₁) ⟶ (mapHomotopyCategory F).obj (mk Y₂))
  rw [hφ, hψ]
  exact h.map F

/-- Lifting a compatible family of levelwise natural isomorphisms `(F ≫ π_n ≅ G ≫ π_n)_n` into the
loop tower `T` to a homotopy `AreHomotopic F G`. -/
private theorem areHomotopic_into_loopTower {D K : SSet.{u}} [D.Quasicategory]
    (hD : IsPointed D) (hpD : AdmitsPullbacks D)
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t)
    {F G : K ⟶ AmbientTower.towerHomotopyEqualizer
      (Functor.ofOpSequence (X := fun _ => D) (fun _ => loopFunctor t))}
    (u : ∀ n, functorHomotopyObj (F ≫ loopTowerProj (loopFunctor t) n) ⟶
      functorHomotopyObj (G ≫ loopTowerProj (loopFunctor t) n))
    (hu : ∀ n, IsIso (u n))
    (hcoh : ∀ n,
      let α_nat := natTransHom (homotopyCast (loopTowerIso_comp_ev0 (loopFunctor t) n)
        (loopTowerIso_comp_ev1 (loopFunctor t) n) (coherentHomotopy (loopTowerIso (loopFunctor t) n)))
      u n ≫ natTransWhiskerLeft G rfl (Category.assoc G (loopTowerProj (loopFunctor t) (n + 1)) (loopFunctor t)).symm α_nat =
        natTransWhiskerLeft F rfl (Category.assoc F (loopTowerProj (loopFunctor t) (n + 1)) (loopFunctor t)).symm α_nat ≫
          natTransWhiskerRight (loopFunctor t) rfl rfl (u (n + 1))) :
    AreHomotopic F G := by
  let Ω := loopFunctor t
  let Y := Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)
  let T := AmbientTower.towerHomotopyEqualizer Y
  let π (n : ℕ) : T ⟶ D := loopTowerProj Ω n
  let α_map (n : ℕ) : T ⟶ (ihom J).obj D := loopTowerIso Ω n
  have h0 (n : ℕ) : α_map n ≫ evalAtVertex SSet.coherentIso.x₀ D = π n :=
    loopTowerIso_comp_ev0 Ω n
  have h1 (n : ℕ) : α_map n ≫ evalAtVertex SSet.coherentIso.x₁ D = π (n + 1) ≫ Ω :=
    loopTowerIso_comp_ev1 Ω n
  have : ∀ n, (Y.obj (op n)).Quasicategory := fun _ => inferInstanceAs D.Quasicategory
  have : T.Quasicategory := quasicategory_towerHomotopyEqualizer Y
  have : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  have : ((ihom J).obj D).Quasicategory := functorSimplicialSet_quasicategory J D
  have : ((ihom K).obj ((ihom J).obj D)).Quasicategory :=
    functorSimplicialSet_quasicategory K ((ihom J).obj D)
  have : (((ihom K).obj D) ⊗ ((ihom K).obj D)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  -- Step 1: Represent each `u n` by a homotopy `H n : F ≫ π n ⟶ G ≫ π n`.
  have hH_ex (n : ℕ) : ∃ H : SSet.Homotopy (F ≫ π n) (G ≫ π n), natTransHom H = u n :=
    exists_natTransHom_eq (u n)
  choose H hH using hH_ex
  -- Step 2: Lift each pair `(H n, H (n + 1) ≫ Ω)` along the inner fibration
  -- `p_K : Fun(K, Fun(J, D)) ⟶ Fun(K, D) ⊗ Fun(K, D)`!
  let p_K : (ihom K).obj ((ihom J).obj D) ⟶ ((ihom K).obj D) ⊗ ((ihom K).obj D) :=
    lift ((ihom K).map (evalAtVertex SSet.coherentIso.x₀ D))
      ((ihom K).map (evalAtVertex SSet.coherentIso.x₁ D))
  have hp_K_fib : InnerFibration p_K := innerFibration_ihom_coherentEval K D
  have hK_ex (n : ℕ) : ∃ K_n : K ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom J).obj D,
      SSet.ι₀ ≫ K_n = F ≫ α_map n ∧
      SSet.ι₁ ≫ K_n = G ≫ α_map n ∧
      K_n ≫ evalAtVertex SSet.coherentIso.x₀ D = (H n).h ∧
      K_n ≫ evalAtVertex SSet.coherentIso.x₁ D = (H (n + 1)).h ≫ Ω := by
    -- Lift `u n` across the equivalence `mapHomotopyCategory ((ihom K).map ev₀)` to `w_n`.
    obtain ⟨w_n, hw_0⟩ := exists_lift_evalAtVertex_x₀
      (by rw [Category.assoc, h0 n]) (by rw [Category.assoc, h0 n]) (u n)
    -- Show `w_n ▷ ev₁ = u (n + 1) ▷ Ω` by naturality of `coherentHomotopy` and `hcoh n`!
    have hcoh_n := hcoh n
    have hnat := coherentHomotopy_naturality w_n
    have hF0 : (F ≫ α_map n) ≫ evalAtVertex SSet.coherentIso.x₀ D = F ≫ π n := by
      rw [Category.assoc, h0 n]
    have hG0 : (G ≫ α_map n) ≫ evalAtVertex SSet.coherentIso.x₀ D = G ≫ π n := by
      rw [Category.assoc, h0 n]
    have hF1 : (F ≫ α_map n) ≫ evalAtVertex SSet.coherentIso.x₁ D = (F ≫ π (n + 1)) ≫ Ω := by
      rw [Category.assoc, h1 n, Category.assoc]
    have hG1 : (G ≫ α_map n) ≫ evalAtVertex SSet.coherentIso.x₁ D = (G ≫ π (n + 1)) ≫ Ω := by
      rw [Category.assoc, h1 n, Category.assoc]
    have hcast_F : natTransWhiskerLeft F rfl (Category.assoc F (π (n + 1)) Ω).symm
        (natTransHom (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n)))) =
        eqToHom (congrArg functorHomotopyObj hF0.symm) ≫
        natTransHom (coherentHomotopy (F ≫ α_map n)) ≫
        eqToHom (congrArg functorHomotopyObj hF1) := by
      have hpre_h : (F ▷ Δ[1]) ≫ (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n))).h =
          (coherentHomotopy (F ≫ α_map n)).h :=
        (congrArg ((F ▷ Δ[1]) ≫ ·) (homotopyCast_h _ _ _)).trans (coherentHomotopy_precomp_h F (α_map n))
      have hcc := natTransWhiskerLeft_natTransHom F rfl (Category.assoc F (π (n + 1)) Ω).symm
        (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n)))
        (homotopyCast hF0 hF1 (coherentHomotopy (F ≫ α_map n)))
        (hpre_h.trans (homotopyCast_h _ _ _).symm).symm
      rw [hcc, natTransHom_homotopyCast]
    have hcast_G : natTransWhiskerLeft G rfl (Category.assoc G (π (n + 1)) Ω).symm
        (natTransHom (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n)))) =
        eqToHom (congrArg functorHomotopyObj hG0.symm) ≫
        natTransHom (coherentHomotopy (G ≫ α_map n)) ≫
        eqToHom (congrArg functorHomotopyObj hG1) := by
      have hpre_h : (G ▷ Δ[1]) ≫ (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n))).h =
          (coherentHomotopy (G ≫ α_map n)).h :=
        (congrArg ((G ▷ Δ[1]) ≫ ·) (homotopyCast_h _ _ _)).trans (coherentHomotopy_precomp_h G (α_map n))
      have hcc := natTransWhiskerLeft_natTransHom G rfl (Category.assoc G (π (n + 1)) Ω).symm
        (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n)))
        (homotopyCast hG0 hG1 (coherentHomotopy (G ≫ α_map n)))
        (hpre_h.trans (homotopyCast_h _ _ _).symm).symm
      rw [hcc, natTransHom_homotopyCast]
    have hw_1 : natTransWhiskerRight (evalAtVertex SSet.coherentIso.x₁ D) hF1 hG1 w_n =
        natTransWhiskerRight Ω rfl rfl (u (n + 1)) := by
      have h_iso_F : IsIso (natTransHom (coherentHomotopy (F ≫ α_map n))) :=
        isIso_natTransHom_coherentHomotopy (F ≫ α_map n)
      obtain ⟨p0, q0, hwr0⟩ := natTransWhiskerRight_eq (evalAtVertex SSet.coherentIso.x₀ D)
        (f := F ≫ α_map n) (g := G ≫ α_map n) rfl rfl
      obtain ⟨p0', q0', hwr0'⟩ := natTransWhiskerRight_eq (evalAtVertex SSet.coherentIso.x₀ D)
        (f := F ≫ α_map n) (g := G ≫ α_map n) hF0 hG0
      obtain ⟨p1, q1, hwr1⟩ := natTransWhiskerRight_eq (evalAtVertex SSet.coherentIso.x₁ D)
        (f := F ≫ α_map n) (g := G ≫ α_map n) rfl rfl
      obtain ⟨p1', q1', hwr1'⟩ := natTransWhiskerRight_eq (evalAtVertex SSet.coherentIso.x₁ D)
        (f := F ≫ α_map n) (g := G ≫ α_map n) hF1 hG1
      have hu_eq : u n = eqToHom (congrArg functorHomotopyObj hF0.symm) ≫
          natTransWhiskerRight (evalAtVertex SSet.coherentIso.x₀ D) rfl rfl w_n ≫
          eqToHom (congrArg functorHomotopyObj hG0) := by
        rw [← hw_0, hwr0, hwr0']
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      dsimp only at hcoh_n
      rw [hcast_F, hcast_G, hu_eq] at hcoh_n
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hcoh_n
      rw [← Category.assoc _ (natTransHom (coherentHomotopy (G ≫ α_map n))), hnat] at hcoh_n
      simp only [Category.assoc] at hcoh_n
      have h1' := (cancel_epi (eqToHom (congrArg functorHomotopyObj hF0.symm))).mp hcoh_n
      have h2' := (cancel_epi (natTransHom (coherentHomotopy (F ≫ α_map n)))).mp h1'
      have h3' := congrArg (eqToHom (congrArg functorHomotopyObj hF1.symm) ≫ ·) h2'
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h3'
      rw [hwr1']
      rw [hwr1] at h3'
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using h3'
    -- Build the target edge `e_pair` in `Fun(K, D) ⊗ Fun(K, D)` from `H n` and `H (n+1) ≫ Ω`.
    have heq_f0 : (p_K.app (op ⦋0⦌) (functionSpaceVertexEquiv K ((ihom J).obj D) (F ≫ α_map n))).1 =
        functionSpaceVertexEquiv K D (F ≫ π n) := by
      change ((ihom K).map (evalAtVertex SSet.coherentIso.x₀ D)).app (op ⦋0⦌)
        (functionSpaceVertexEquiv K ((ihom J).obj D) (F ≫ α_map n)) = _
      rw [functionSpaceVertexEquiv_post, hF0]
    have heq_g0 : (p_K.app (op ⦋0⦌) (functionSpaceVertexEquiv K ((ihom J).obj D) (G ≫ α_map n))).1 =
        functionSpaceVertexEquiv K D (G ≫ π n) := by
      change ((ihom K).map (evalAtVertex SSet.coherentIso.x₀ D)).app (op ⦋0⦌)
        (functionSpaceVertexEquiv K ((ihom J).obj D) (G ≫ α_map n)) = _
      rw [functionSpaceVertexEquiv_post, hG0]
    have heq_f1 : (p_K.app (op ⦋0⦌) (functionSpaceVertexEquiv K ((ihom J).obj D) (F ≫ α_map n))).2 =
        functionSpaceVertexEquiv K D ((F ≫ π (n + 1)) ≫ Ω) := by
      change ((ihom K).map (evalAtVertex SSet.coherentIso.x₁ D)).app (op ⦋0⦌)
        (functionSpaceVertexEquiv K ((ihom J).obj D) (F ≫ α_map n)) = _
      rw [functionSpaceVertexEquiv_post, hF1]
    have heq_g1 : (p_K.app (op ⦋0⦌) (functionSpaceVertexEquiv K ((ihom J).obj D) (G ≫ α_map n))).2 =
        functionSpaceVertexEquiv K D ((G ≫ π (n + 1)) ≫ Ω) := by
      change ((ihom K).map (evalAtVertex SSet.coherentIso.x₁ D)).app (op ⦋0⦌)
        (functionSpaceVertexEquiv K ((ihom J).obj D) (G ≫ α_map n)) = _
      rw [functionSpaceVertexEquiv_post, hG1]
    let e_pair : Edge (p_K.app (op ⦋0⦌) (functionSpaceVertexEquiv K ((ihom J).obj D) (F ≫ α_map n)))
        (p_K.app (op ⦋0⦌) (functionSpaceVertexEquiv K ((ihom J).obj D) (G ≫ α_map n))) :=
      Edge.mk ((natTransEdge (H n)).edge, (natTransEdge (homotopyPostcomp Ω (H (n + 1)))).edge)
        (Prod.ext ((natTransEdge (H n)).src_eq.trans heq_f0.symm)
          ((natTransEdge (homotopyPostcomp Ω (H (n + 1)))).src_eq.trans heq_f1.symm))
        (Prod.ext ((natTransEdge (H n)).tgt_eq.trans heq_g0.symm)
          ((natTransEdge (homotopyPostcomp Ω (H (n + 1)))).tgt_eq.trans heq_g1.symm))
    obtain ⟨e_w₀, he_w₀⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom w_n
    let e_w : Edge (functionSpaceVertexEquiv K ((ihom J).obj D) (F ≫ α_map n))
        (functionSpaceVertexEquiv K ((ihom J).obj D) (G ≫ α_map n)) :=
      Edge.mk e_w₀.edge e_w₀.src_eq e_w₀.tgt_eq
    have he_w : homMk e_w = w_n := he_w₀
    have hp_w : homMk (e_w.map p_K) = homMk e_pair := by
      have hmap_eq : ∀ {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
          {f₁ f₂ : A ⟶ B} (hf : f₁ = f₂) {x y : A _⦋0⦌} (u' : mk x ⟶ mk y),
          (mapHomotopyCategory f₁).map u' =
            eqToHom (congrArg (fun k : A ⟶ B => (mapHomotopyCategory k).obj (mk x)) hf) ≫
            (mapHomotopyCategory f₂).map u' ≫
            eqToHom (congrArg (fun k : A ⟶ B => (mapHomotopyCategory k).obj (mk y)) hf.symm) := by
        rintro _ _ _ _ f₁ _ rfl _ _ u'
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rw [← SSet.mapHomotopyCategory_map_homMk, he_w, ← he_w, SSet.mapHomotopyCategory_map_homMk,
        homMk_prod_eq_iff]
      constructor
      · have he1 : (e_w.map p_K).map (fst _ _) = e_w.map (p_K ≫ fst _ _) := Edge.ext rfl
        rw [he1, ← SSet.mapHomotopyCategory_map_homMk, he_w]
        have hpfst : p_K ≫ fst _ _ = (ihom K).map (evalAtVertex SSet.coherentIso.x₀ D) :=
          CartesianMonoidalCategory.lift_fst _ _
        obtain ⟨p, q, hwr⟩ := natTransWhiskerRight_eq (evalAtVertex SSet.coherentIso.x₀ D)
          (f := F ≫ α_map n) (g := G ≫ α_map n) hF0 hG0
        rw [hwr] at hw_0
        have h1' : (mapHomotopyCategory ((ihom K).map (evalAtVertex SSet.coherentIso.x₀ D))).map w_n =
            eqToHom p.symm ≫ u n ≫ eqToHom q.symm := by
          have h3 := congrArg (eqToHom p.symm ≫ · ≫ eqToHom q.symm) hw_0
          simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.comp_id] using h3
        have h2' : homMk (e_pair.map (fst _ _)) =
            eqToHom (congrArg mk heq_f0) ≫ u n ≫ eqToHom (congrArg mk heq_g0.symm) := by
          rw [← hH n]
          have haux : ∀ {v₁ v₂ : ((ihom K).obj D) _⦋0⦌} (e₁ : Edge v₁ v₂)
              (hv1 : v₁ = functionSpaceVertexEquiv K D (F ≫ π n))
              (hv2 : v₂ = functionSpaceVertexEquiv K D (G ≫ π n)),
              e₁.edge = (natTransEdge (H n)).edge →
              homMk e₁ = eqToHom (congrArg mk hv1) ≫ natTransHom (H n) ≫ eqToHom (congrArg mk hv2.symm) := by
            rintro _ _ e₁ rfl rfl he
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            exact congrArg homMk (Edge.ext he)
          exact haux (e_pair.map (fst _ _)) heq_f0 heq_g0 rfl
        rw [hmap_eq hpfst w_n, h1', h2']
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]; rfl
      · have he2 : (e_w.map p_K).map (snd _ _) = e_w.map (p_K ≫ snd _ _) := Edge.ext rfl
        rw [he2, ← SSet.mapHomotopyCategory_map_homMk, he_w]
        have hpsnd : p_K ≫ snd _ _ = (ihom K).map (evalAtVertex SSet.coherentIso.x₁ D) :=
          CartesianMonoidalCategory.lift_snd _ _
        obtain ⟨p, q, hwr⟩ := natTransWhiskerRight_eq (evalAtVertex SSet.coherentIso.x₁ D)
          (f := F ≫ α_map n) (g := G ≫ α_map n) hF1 hG1
        rw [hwr] at hw_1
        have h1' : (mapHomotopyCategory ((ihom K).map (evalAtVertex SSet.coherentIso.x₁ D))).map w_n =
            eqToHom p.symm ≫ natTransWhiskerRight Ω rfl rfl (u (n + 1)) ≫ eqToHom q.symm := by
          have h3 := congrArg (eqToHom p.symm ≫ · ≫ eqToHom q.symm) hw_1
          simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.comp_id] using h3
        have h2' : homMk (e_pair.map (snd _ _)) =
            eqToHom (congrArg mk heq_f1) ≫ natTransWhiskerRight Ω rfl rfl (u (n + 1)) ≫
              eqToHom (congrArg mk heq_g1.symm) := by
          rw [← hH (n + 1), natTransWhiskerRight_natTransHom Ω rfl rfl (H (n + 1))
            (homotopyPostcomp Ω (H (n + 1))) rfl]
          have haux : ∀ {v₁ v₂ : ((ihom K).obj D) _⦋0⦌} (e₁ : Edge v₁ v₂)
              (hv1 : v₁ = functionSpaceVertexEquiv K D ((F ≫ π (n + 1)) ≫ Ω))
              (hv2 : v₂ = functionSpaceVertexEquiv K D ((G ≫ π (n + 1)) ≫ Ω)),
              e₁.edge = (natTransEdge (homotopyPostcomp Ω (H (n + 1)))).edge →
              homMk e₁ = eqToHom (congrArg mk hv1) ≫ natTransHom (homotopyPostcomp Ω (H (n + 1))) ≫
                eqToHom (congrArg mk hv2.symm) := by
            rintro _ _ e₁ rfl rfl he
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            exact congrArg homMk (Edge.ext he)
          exact haux (e_pair.map (snd _ _)) heq_f1 heq_g1 rfl
        rw [hmap_eq hpsnd w_n, h1', h2']
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]; rfl
    -- Lift `e_pair` along the inner fibration `p_K`!
    have : InnerFibration p_K := hp_K_fib
    obtain ⟨e_K, he_K, -⟩ :=
      LeanFormalizations.Quasicategories.exists_edge_representative_of_innerFibration
        p_K e_w e_pair hp_w
    let K_n : K ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom J).obj D := uncurry (SSet.yonedaEquiv.symm e_K.edge)
    have hK_0 : SSet.ι₀ ≫ K_n = F ≫ α_map n := by
      have h1 := LocalEquivalences.functionSpaceVertexEquiv_symm_app
        (SSet.yonedaEquiv.symm e_K.edge) (stdSimplex.obj₀Equiv.symm 0)
      rw [HigherAlgebra.Quasicategories.edge_app_zero e_K, Equiv.symm_apply_apply] at h1
      exact h1.symm
    have hK_1 : SSet.ι₁ ≫ K_n = G ≫ α_map n := by
      have h1 := LocalEquivalences.functionSpaceVertexEquiv_symm_app
        (SSet.yonedaEquiv.symm e_K.edge) (stdSimplex.obj₀Equiv.symm 1)
      rw [HigherAlgebra.Quasicategories.edge_app_one e_K, Equiv.symm_apply_apply] at h1
      exact h1.symm
    have hK_ev0 : K_n ≫ evalAtVertex SSet.coherentIso.x₀ D = (H n).h := by
      have he0 : (e_K.map ((ihom K).map (evalAtVertex SSet.coherentIso.x₀ D))).edge =
          (natTransEdge (H n)).edge := by
        have h1 := congrArg (fun x => (fst ((ihom K).obj D) ((ihom K).obj D)).app (op ⦋1⦌) x.edge) he_K
        have h2 : (fst ((ihom K).obj D) ((ihom K).obj D)).app (op ⦋1⦌) (p_K.app (op ⦋1⦌) e_K.edge) =
            ((ihom K).map (evalAtVertex SSet.coherentIso.x₀ D)).app (op ⦋1⦌) e_K.edge := by
          rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
            show p_K ≫ fst _ _ = (ihom K).map (evalAtVertex SSet.coherentIso.x₀ D) from
              CartesianMonoidalCategory.lift_fst _ _]
        exact h2.symm.trans h1
      have h2 := congrArg SSet.yonedaEquiv.symm he0
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at h2
      have h3 := congrArg uncurry h2
      rw [uncurry_natural_right] at h3
      exact h3.trans (by rw [show SSet.yonedaEquiv.symm (natTransEdge (H n)).edge = curry (H n).h from
        Equiv.symm_apply_apply _ _, uncurry_curry])
    have hK_ev1 : K_n ≫ evalAtVertex SSet.coherentIso.x₁ D = (H (n + 1)).h ≫ Ω := by
      have he1 : (e_K.map ((ihom K).map (evalAtVertex SSet.coherentIso.x₁ D))).edge =
          (natTransEdge (homotopyPostcomp Ω (H (n + 1)))).edge := by
        have h1 := congrArg (fun x => (snd ((ihom K).obj D) ((ihom K).obj D)).app (op ⦋1⦌) x.edge) he_K
        have h2 : (snd ((ihom K).obj D) ((ihom K).obj D)).app (op ⦋1⦌) (p_K.app (op ⦋1⦌) e_K.edge) =
            ((ihom K).map (evalAtVertex SSet.coherentIso.x₁ D)).app (op ⦋1⦌) e_K.edge := by
          rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
            show p_K ≫ snd _ _ = (ihom K).map (evalAtVertex SSet.coherentIso.x₁ D) from
              CartesianMonoidalCategory.lift_snd _ _]
        exact h2.symm.trans h1
      have h2 := congrArg SSet.yonedaEquiv.symm he1
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at h2
      have h3 := congrArg uncurry h2
      rw [uncurry_natural_right] at h3
      exact h3.trans (by rw [show SSet.yonedaEquiv.symm (natTransEdge (homotopyPostcomp Ω (H (n + 1)))).edge =
        curry (homotopyPostcomp Ω (H (n + 1))).h from Equiv.symm_apply_apply _ _, uncurry_curry]; rfl)
    exact ⟨K_n, hK_0, hK_1, hK_ev0, hK_ev1⟩
  choose K_n hK_0 hK_1 hK_ev0 hK_ev1 using hK_ex
  -- Step 3: Assemble `(H n)_n` and `(K_n)_n` into a homotopy `H_T : F ⟶ G` in `T`.
  let Hh (n : ℕ) : K ⊗ (Δ[1] : SSet.{u}) ⟶ D := (H n).h
  let H_prod : K ⊗ (Δ[1] : SSet.{u}) ⟶ AmbientTower.towerProduct Y :=
    towerProdLift Ω Hh
  let K_prod : K ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom J).obj (AmbientTower.towerProduct Y) :=
    curry (towerProdLift Ω fun m => uncurry (K_n m))
  have hK_proj (n : ℕ) : K_prod ≫ (ihom J).map (towerProdProj Ω n) = K_n n := by
    apply uncurry_injective
    rw [uncurry_natural_right]
    dsimp only [K_prod]
    rw [uncurry_curry, towerProdLift_comp_proj]
  have hcompat : H_prod ≫ AmbientTower.towerDiagShift Y =
      K_prod ≫ AmbientTower.towerCoherentEval Y := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval,
        CartesianMonoidalCategory.lift_fst, Category.comp_id]
      apply towerProd_hom_ext Ω
      intro n
      rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, hK_proj n,
        hK_ev0 n, towerProdLift_comp_proj]
    · simp only [Category.assoc, AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval,
        CartesianMonoidalCategory.lift_snd]
      apply towerProd_hom_ext Ω
      intro n
      rw [Category.assoc, towerShift_comp_proj, Category.assoc, ← ihom_map_comp_evalAtVertex,
        ← Category.assoc K_prod, hK_proj n, hK_ev1 n, ← Category.assoc, towerProdLift_comp_proj]
  let H_T : SSet.Homotopy F G :=
    { h := pullback.lift H_prod K_prod hcompat
      h₀ := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          apply towerProd_hom_ext Ω; intro n
          rw [Category.assoc, towerProdLift_comp_proj, Category.assoc]
          exact (H n).h₀
        · rw [Category.assoc, pullback.lift_snd]
          apply uncurry_injective; apply towerProd_hom_ext Ω; intro n
          rw [uncurry_natural_left]
          dsimp only [K_prod]
          rw [uncurry_curry, Category.assoc, towerProdLift_comp_proj, ← uncurry_natural_left,
            hK_0 n]
          exact (uncurry_natural_right (F ≫ pullback.snd _ _) (towerProdProj Ω n)).symm
      h₁ := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          apply towerProd_hom_ext Ω; intro n
          rw [Category.assoc, towerProdLift_comp_proj, Category.assoc]
          exact (H n).h₁
        · rw [Category.assoc, pullback.lift_snd]
          apply uncurry_injective; apply towerProd_hom_ext Ω; intro n
          rw [uncurry_natural_left]
          dsimp only [K_prod]
          rw [uncurry_curry, Category.assoc, towerProdLift_comp_proj, ← uncurry_natural_left,
            hK_1 n]
          exact (uncurry_natural_right (G ≫ pullback.snd _ _) (towerProdProj Ω n)).symm
      rel := ((Subcomplex.isInitialBot (X := K)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  -- Step 4: Verify `IsIso (natTransHom H_T)` via levelwise equivalence detection!
  have hiso_edge : ∀ {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌} (e : Edge x y),
      IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) ↔ IsIso (homMk e) := by
    intro X _ x y e
    rcases e with ⟨edge, rfl, rfl⟩
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm edge)))) ↔
      IsIso (homMk (Edge.mk' edge))
    rw [Equiv.apply_symm_apply]
  have hHT_iso : IsIso (natTransHom H_T) := by
    rw [isIso_iff_isIso_natTransComponent]
    intro v
    rw [natTransComponent_natTransHom, ← hiso_edge]
    rw [isEquivalenceEdge_loopTower_iff hD hpD ht]
    intro n
    have hcomp : SSet.yonedaEquiv.symm (homEdge H_T v).edge ≫ loopTowerProj Ω n =
        SSet.yonedaEquiv.symm (homEdge (H n) v).edge := by
      rw [SliceClassification.homEdge_yoneda, SliceClassification.homEdge_yoneda, Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      dsimp only [H_T, loopTowerProj]
      rw [← Category.assoc, pullback.lift_fst, towerProdLift_comp_proj]
    rw [hcomp, hiso_edge]
    have hiso_n : IsIso (natTransComponent (natTransHom (H n)) v) :=
      (isIso_iff_isIso_natTransComponent _).mp (hH n ▸ hu n) v
    rwa [natTransComponent_natTransHom] at hiso_n
  exact (areHomotopic_iff_functionSpaceIsoClass_eq F G).mpr (Quotient.sound ⟨asIso (natTransHom H_T)⟩)

/-! ### Part 3: Levelwise loop functor `Ω_star` is a categorical equivalence on `T` -/

private theorem categoricalEquivalences_levelwiseLoop {D : SSet.{u}} [D.Quasicategory]
    (hD : IsPointed D) (hpD : AdmitsPullbacks D)
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t) :
    ∃ Ω_star : AmbientTower.towerHomotopyEqualizer
        (Functor.ofOpSequence (X := fun _ => D) (fun _ => loopFunctor t)) ⟶
        AmbientTower.towerHomotopyEqualizer
        (Functor.ofOpSequence (X := fun _ => D) (fun _ => loopFunctor t)),
      (∀ n, Ω_star ≫ loopTowerProj (loopFunctor t) n = loopTowerProj (loopFunctor t) n ≫ loopFunctor t) ∧
      (∀ n, Ω_star ≫ loopTowerIso (loopFunctor t) n = loopTowerIso (loopFunctor t) n ≫ (ihom J).map (loopFunctor t)) ∧
      SSet.categoricalEquivalences Ω_star := by
  let Ω := loopFunctor t
  let Y := Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)
  let T := AmbientTower.towerHomotopyEqualizer Y
  let π (n : ℕ) : T ⟶ D := loopTowerProj Ω n
  let α_map (n : ℕ) : T ⟶ (ihom J).obj D := loopTowerIso Ω n
  have : ∀ n, (Y.obj (op n)).Quasicategory := fun _ => inferInstanceAs D.Quasicategory
  have : T.Quasicategory := quasicategory_towerHomotopyEqualizer Y
  have h0 (n : ℕ) : α_map n ≫ evalAtVertex SSet.coherentIso.x₀ D = π n :=
    loopTowerIso_comp_ev0 Ω n
  have h1 (n : ℕ) : α_map n ≫ evalAtVertex SSet.coherentIso.x₁ D = π (n + 1) ≫ Ω :=
    loopTowerIso_comp_ev1 Ω n
  let Ω_prod : AmbientTower.towerProduct Y ⟶ AmbientTower.towerProduct Y :=
    towerProdLift Ω fun n => towerProdProj Ω n ≫ Ω
  let shift_prod : AmbientTower.towerProduct Y ⟶ AmbientTower.towerProduct Y :=
    towerProdLift Ω fun n => towerProdProj Ω (n + 1)
  have hΩ_comm_shift : Ω_prod ≫ AmbientTower.towerShift Y = AmbientTower.towerShift Y ≫ Ω_prod := by
    apply towerProd_hom_ext Ω; intro n
    rw [Category.assoc, towerShift_comp_proj, ← Category.assoc, towerProdLift_comp_proj,
      Category.assoc, Category.assoc, towerProdLift_comp_proj, ← Category.assoc (AmbientTower.towerShift Y),
      towerShift_comp_proj, Category.assoc]
  have hshift_comm_shift :
      shift_prod ≫ AmbientTower.towerShift Y = AmbientTower.towerShift Y ≫ shift_prod := by
    apply towerProd_hom_ext Ω; intro n
    rw [Category.assoc, towerShift_comp_proj, ← Category.assoc, towerProdLift_comp_proj,
      Category.assoc, towerProdLift_comp_proj, towerShift_comp_proj]
  have hΩ_compat := towerEndo_compat Ω Ω_prod hΩ_comm_shift
  have hshift_compat := towerEndo_compat Ω shift_prod hshift_comm_shift
  let Ω_star : T ⟶ T :=
    pullback.lift (pullback.fst _ _ ≫ Ω_prod) (pullback.snd _ _ ≫ (ihom J).map Ω_prod) hΩ_compat
  let shift_T : T ⟶ T :=
    pullback.lift (pullback.fst _ _ ≫ shift_prod) (pullback.snd _ _ ≫ (ihom J).map shift_prod) hshift_compat
  have hΩ_π (n : ℕ) : Ω_star ≫ π n = π n ≫ Ω := by
    dsimp only [Ω_star, π, loopTowerProj]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, towerProdLift_comp_proj, ← Category.assoc]
  have hΩ_α (n : ℕ) : Ω_star ≫ α_map n = α_map n ≫ (ihom J).map Ω := by
    dsimp only [Ω_star, α_map, loopTowerIso]
    rw [← Category.assoc, pullback.lift_snd, Category.assoc, ← Functor.map_comp,
      towerProdLift_comp_proj, Functor.map_comp, ← Category.assoc]
  have hshift_π (n : ℕ) : shift_T ≫ π n = π (n + 1) := by
    dsimp only [shift_T, π, loopTowerProj]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, towerProdLift_comp_proj]
  have hshift_α (n : ℕ) : shift_T ≫ α_map n = α_map (n + 1) := by
    dsimp only [shift_T, α_map, loopTowerIso]
    rw [← Category.assoc, pullback.lift_snd, Category.assoc, ← Functor.map_comp,
      towerProdLift_comp_proj]
  have hcomm : Ω_star ≫ shift_T = shift_T ≫ Ω_star := by
    have hprod : Ω_prod ≫ shift_prod = shift_prod ≫ Ω_prod := by
      apply towerProd_hom_ext Ω; intro n
      rw [Category.assoc, towerProdLift_comp_proj, towerProdLift_comp_proj, Category.assoc,
        towerProdLift_comp_proj, ← Category.assoc, towerProdLift_comp_proj]
    apply pullback.hom_ext
    · dsimp only [Ω_star, shift_T]
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hprod]
    · dsimp only [Ω_star, shift_T]
      simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, ← Functor.map_comp, hprod]
  let α_nat (n : ℕ) : functorHomotopyObj (π n) ⟶ functorHomotopyObj (π (n + 1) ≫ Ω) :=
    natTransHom (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n)))
  have hα_iso (n : ℕ) : IsIso (α_nat n) := by
    have : IsIso (natTransHom (coherentHomotopy (α_map n))) :=
      isIso_natTransHom_coherentHomotopy (α_map n)
    exact isIso_natTransHom_homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n))
  have hGπ (n : ℕ) : (shift_T ≫ Ω_star) ≫ π n = π (n + 1) ≫ Ω := by
    rw [Category.assoc, hΩ_π, ← Category.assoc, hshift_π]
  have hGπ_Ω (n : ℕ) : (shift_T ≫ Ω_star) ≫ π (n + 1) ≫ Ω = (π (n + 2) ≫ Ω) ≫ Ω := by
    rw [← Category.assoc, hGπ (n + 1)]
  have hGα (n : ℕ) : (shift_T ≫ Ω_star) ≫ α_map n = α_map (n + 1) ≫ (ihom J).map Ω := by
    rw [Category.assoc, hΩ_α, ← Category.assoc, hshift_α]
  have hG_whisker (n : ℕ) :
      natTransWhiskerLeft (shift_T ≫ Ω_star) (hGπ n) (hGπ_Ω n) (α_nat n) =
      natTransWhiskerRight Ω rfl rfl (α_nat (n + 1)) := by
    have hh : ((shift_T ≫ Ω_star) ▷ Δ[1]) ≫
        (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n))).h =
        (homotopyCast (h0 (n + 1)) (h1 (n + 1)) (coherentHomotopy (α_map (n + 1)))).h ≫ Ω := by
      rw [homotopyCast_h, homotopyCast_h]
      refine (coherentHomotopy_precomp_h (shift_T ≫ Ω_star) (α_map n)).trans ?_
      dsimp only [coherentHomotopy]
      rw [hGα n, uncurry_natural_right]; simp only [Category.assoc]
    let Hpost : SSet.Homotopy (π (n + 1) ≫ Ω) ((π (n + 2) ≫ Ω) ≫ Ω) :=
      homotopyPostcomp Ω (homotopyCast (h0 (n + 1)) (h1 (n + 1)) (coherentHomotopy (α_map (n + 1))))
    have hl := natTransWhiskerLeft_natTransHom (shift_T ≫ Ω_star) (hGπ n) (hGπ_Ω n)
      (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n))) Hpost hh.symm
    have hr := natTransWhiskerRight_natTransHom Ω rfl rfl
      (homotopyCast (h0 (n + 1)) (h1 (n + 1)) (coherentHomotopy (α_map (n + 1)))) Hpost rfl
    exact hl.trans hr.symm
  have hhom : AreHomotopic (𝟙 T) (shift_T ≫ Ω_star) := by
    refine areHomotopic_into_loopTower hD hpD ht
      (fun n => eqToHom (congrArg functorHomotopyObj (Category.id_comp (π n))) ≫
        α_nat n ≫ eqToHom (congrArg functorHomotopyObj (hGπ n).symm))
      (fun n => inferInstance)
      (fun n => ?_)
    have hL_eq : ((shift_T ≫ Ω_star) ≫ π (n + 1)) ≫ Ω = (π (n + 2) ≫ Ω) ≫ Ω :=
      congrArg (· ≫ Ω) (hGπ (n + 1))
    have hL : natTransWhiskerLeft (shift_T ≫ Ω_star) rfl
        (Category.assoc (shift_T ≫ Ω_star) (π (n + 1)) Ω).symm (α_nat n) =
        eqToHom (congrArg functorHomotopyObj (hGπ n)) ≫
        natTransWhiskerRight Ω rfl rfl (α_nat (n + 1)) ≫
        eqToHom (congrArg functorHomotopyObj hL_eq.symm) := by
      have hwl := natTransWhiskerLeft_eq (shift_T ≫ Ω_star) (f := π n) (g := π (n + 1) ≫ Ω)
        rfl (Category.assoc (shift_T ≫ Ω_star) (π (n + 1)) Ω).symm
      have hwl2 := natTransWhiskerLeft_eq (shift_T ≫ Ω_star) (f := π n) (g := π (n + 1) ≫ Ω)
        (hGπ n) (hGπ_Ω n)
      obtain ⟨p1, q1, h1'⟩ := hwl
      obtain ⟨p2, q2, h2'⟩ := hwl2
      have hGw := hG_whisker n
      rw [h2'] at hGw
      rw [h1', ← hGw]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hId_eq : (𝟙 T ≫ π (n + 1)) ≫ Ω = π (n + 1) ≫ Ω :=
      congrArg (· ≫ Ω) (Category.id_comp (π (n + 1)))
    have hId : natTransWhiskerLeft (𝟙 T) rfl (Category.assoc (𝟙 T) (π (n + 1)) Ω).symm (α_nat n) =
        eqToHom (congrArg functorHomotopyObj (Category.id_comp (π n))) ≫
        α_nat n ≫
        eqToHom (congrArg functorHomotopyObj hId_eq.symm) := by
      have h1' : natTransWhiskerLeft (𝟙 T) (Category.id_comp (π n))
          (Category.id_comp (π (n + 1) ≫ Ω)) (α_nat n) = α_nat n :=
        natTransWhiskerLeft_id_functor (Category.id_comp (π n))
          (Category.id_comp (π (n + 1) ≫ Ω)) (α_nat n)
      obtain ⟨p1, q1, heq1⟩ := natTransWhiskerLeft_eq (𝟙 T) (f := π n) (g := π (n + 1) ≫ Ω)
        rfl (Category.assoc (𝟙 T) (π (n + 1)) Ω).symm
      obtain ⟨p2, q2, heq2⟩ := natTransWhiskerLeft_eq (𝟙 T) (f := π n) (g := π (n + 1) ≫ Ω)
        (Category.id_comp (π n)) (Category.id_comp (π (n + 1) ≫ Ω))
      rw [heq2] at h1'
      rw [heq1]
      conv_rhs => rw [← h1']
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hR : natTransWhiskerRight Ω rfl rfl
        (eqToHom (congrArg functorHomotopyObj (Category.id_comp (π (n + 1)))) ≫
          α_nat (n + 1) ≫ eqToHom (congrArg functorHomotopyObj (hGπ (n + 1)).symm)) =
        eqToHom (congrArg functorHomotopyObj hId_eq) ≫
        natTransWhiskerRight Ω rfl rfl (α_nat (n + 1)) ≫
        eqToHom (congrArg functorHomotopyObj hL_eq.symm) := by
      obtain ⟨p, q, hwr⟩ := natTransWhiskerRight_eq Ω
        (f := 𝟙 T ≫ π (n + 1)) (g := (shift_T ≫ Ω_star) ≫ π (n + 1)) rfl rfl
      obtain ⟨p', q', hwr'⟩ := natTransWhiskerRight_eq Ω
        (f := π (n + 1)) (g := π (n + 2) ≫ Ω) rfl rfl
      rw [hwr, hwr']
      simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_trans]
    change (eqToHom (congrArg functorHomotopyObj (Category.id_comp (π n))) ≫
        α_nat n ≫ eqToHom (congrArg functorHomotopyObj (hGπ n).symm)) ≫
      natTransWhiskerLeft (shift_T ≫ Ω_star) rfl (Category.assoc (shift_T ≫ Ω_star) (π (n + 1)) Ω).symm (α_nat n) =
      natTransWhiskerLeft (𝟙 T) rfl (Category.assoc (𝟙 T) (π (n + 1)) Ω).symm (α_nat n) ≫
      natTransWhiskerRight Ω rfl rfl (eqToHom (congrArg functorHomotopyObj (Category.id_comp (π (n + 1)))) ≫
        α_nat (n + 1) ≫ eqToHom (congrArg functorHomotopyObj (hGπ (n + 1)).symm))
    rw [hL, hId, hR]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hcat_eq : SSet.categoricalEquivalences Ω_star :=
    (SSet.categoricalEquivalences_iff_exists_inverse Ω_star).mpr
      ⟨shift_T,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp (hcomm ▸ hhom.symm),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hhom.symm⟩
  exact ⟨Ω_star, hΩ_π, hΩ_α, hcat_eq⟩

/-! ### Part 4: Stability of the loop tower -/

private theorem hasSquareMap_of_homotopy_local {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ : Q ⟶ C} (H : SSet.Homotopy s₁ s₂) :
    HasSquareMap (functionSpaceVertexEquiv Q C s₁) (functionSpaceVertexEquiv Q C s₂)
      (natTransComponent (natTransHom H) (squareShapeVertex 0 0))
      (natTransComponent (natTransHom H) (squareShapeVertex 1 1)) := by
  let e : Edge (functionSpaceVertexEquiv Q C s₁) (functionSpaceVertexEquiv Q C s₂) :=
    Edge.mk (SSet.yonedaEquiv (curry H.h))
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const,
          HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
        exact congrArg (functionSpaceVertexEquiv Q C) H.h₀)
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const,
          HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
        exact congrArg (functionSpaceVertexEquiv Q C) H.h₁)
  have hcomp (v : Q _⦋0⦌) :
      (e.map (evalAtVertex v C)).edge = (SliceClassification.homEdge H v).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h)) ≫ evalAtVertex v C = _
    rw [Equiv.symm_apply_apply, SliceClassification.homEdge_yoneda, comp_evalAtVertex, uncurry_curry]
  refine ⟨e, SliceClassification.homEdge H (squareShapeVertex 0 0),
    SliceClassification.homEdge H (squareShapeVertex 1 1),
    hcomp _, hcomp _, (natTransComponent_natTransHom H _).symm,
    (natTransComponent_natTransHom H _).symm⟩

private theorem whiskerLeft_iota0_assoc_braid {A B : SSet.{u}} :
    (A ◁ SSet.ι₀ (X := B)) ≫ (α_ A B (Δ[1] : SSet.{u})).inv ≫ ((β_ A B).hom ▷ Δ[1]) =
    (β_ A B).hom ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
  · simp [SSet.ι₀]

private theorem whiskerLeft_iota1_assoc_braid {A B : SSet.{u}} :
    (A ◁ SSet.ι₁ (X := B)) ≫ (α_ A B (Δ[1] : SSet.{u})).inv ≫ ((β_ A B).hom ▷ Δ[1]) =
    (β_ A B).hom ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
  · simp [SSet.ι₁]

private theorem whiskerLeft_const_assoc_braid {A B : SSet.{u}} (v : B _⦋0⦌) :
    (A ◁ lift (SSet.const v) (𝟙 Δ[1])) ≫ (α_ A B (Δ[1] : SSet.{u})).inv ≫
      ((β_ A B).hom ▷ Δ[1]) =
    lift (SSet.const v) (𝟙 A) ▷ Δ[1] := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  · simp

private theorem hasSquareMap_postcomp_loopSection {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (τ : C ⟶ (ihom Q).obj C) (hτ11 : τ ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C)
    {f g : C ⟶ D} (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) :
    HasSquareMap (familyToSquareVertex (τ ≫ (ihom Q).map f))
      (familyToSquareVertex (τ ≫ (ihom Q).map g))
      (natTransWhiskerLeft (τ ≫ evalAtVertex (squareShapeVertex 0 0) C) rfl rfl φ)
      (natTransWhiskerLeft (𝟙 C) (Category.id_comp f) (Category.id_comp g) φ) := by
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  obtain ⟨H, rfl⟩ := exists_natTransHom_eq φ
  let s₁ : Q ⟶ (ihom C).obj D := curry ((β_ C Q).hom ≫ uncurry (τ ≫ (ihom Q).map f))
  let s₂ : Q ⟶ (ihom C).obj D := curry ((β_ C Q).hom ≫ uncurry (τ ≫ (ihom Q).map g))
  let Hsq : SSet.Homotopy s₁ s₂ :=
    { h := curry ((α_ C Q (Δ[1] : SSet.{u})).inv ≫ ((β_ C Q).hom ▷ Δ[1]) ≫
        (uncurry τ ▷ Δ[1]) ≫ H.h)
      h₀ := by
        apply uncurry_injective
        change uncurry (SSet.ι₀ ≫ _) = uncurry s₁
        rw [uncurry_natural_left, uncurry_curry]
        dsimp only [s₁]
        rw [uncurry_curry, uncurry_natural_right]
        have h1 := whiskerLeft_iota0_assoc_braid (A := C) (B := Q)
        have h2 : SSet.ι₀ ≫ (uncurry τ ▷ Δ[1]) = uncurry τ ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
        calc (C ◁ SSet.ι₀) ≫ (α_ C Q (Δ[1] : SSet.{u})).inv ≫ ((β_ C Q).hom ▷ Δ[1]) ≫
              (uncurry τ ▷ Δ[1]) ≫ H.h
            = ((C ◁ SSet.ι₀) ≫ (α_ C Q (Δ[1] : SSet.{u})).inv ≫ ((β_ C Q).hom ▷ Δ[1])) ≫
                (uncurry τ ▷ Δ[1]) ≫ H.h := by simp only [Category.assoc]
          _ = (β_ C Q).hom ≫ (SSet.ι₀ ≫ (uncurry τ ▷ Δ[1])) ≫ H.h := by rw [h1, Category.assoc, Category.assoc]
          _ = (β_ C Q).hom ≫ uncurry τ ≫ f := by rw [h2, Category.assoc, H.h₀]
      h₁ := by
        apply uncurry_injective
        change uncurry (SSet.ι₁ ≫ _) = uncurry s₂
        rw [uncurry_natural_left, uncurry_curry]
        dsimp only [s₂]
        rw [uncurry_curry, uncurry_natural_right]
        have h1 := whiskerLeft_iota1_assoc_braid (A := C) (B := Q)
        have h2 : SSet.ι₁ ≫ (uncurry τ ▷ Δ[1]) = uncurry τ ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
        calc (C ◁ SSet.ι₁) ≫ (α_ C Q (Δ[1] : SSet.{u})).inv ≫ ((β_ C Q).hom ▷ Δ[1]) ≫
              (uncurry τ ▷ Δ[1]) ≫ H.h
            = ((C ◁ SSet.ι₁) ≫ (α_ C Q (Δ[1] : SSet.{u})).inv ≫ ((β_ C Q).hom ▷ Δ[1])) ≫
                (uncurry τ ▷ Δ[1]) ≫ H.h := by simp only [Category.assoc]
          _ = (β_ C Q).hom ≫ (SSet.ι₁ ≫ (uncurry τ ▷ Δ[1])) ≫ H.h := by rw [h1, Category.assoc, Category.assoc]
          _ = (β_ C Q).hom ≫ uncurry τ ≫ g := by rw [h2, Category.assoc, H.h₁]
      rel := ((Subcomplex.isInitialBot (X := Q)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  have hsm := hasSquareMap_of_homotopy_local Hsq
  have hv1 (v : Q _⦋0⦌) : s₁.app (op ⦋0⦌) v = functionSpaceVertexEquiv C D ((τ ≫ evalAtVertex v C) ≫ f) := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv]
    have hq : functionSpaceVertexEquiv Q ((ihom C).obj D) s₁ =
        familyToSquareVertex (τ ≫ (ihom Q).map f) := rfl
    rw [hq, familyToSquareVertex_evalAtVertex]
    exact congrArg (functionSpaceVertexEquiv C D) (by rw [Category.assoc, ihom_map_comp_evalAtVertex, Category.assoc])
  have hv2 (v : Q _⦋0⦌) : s₂.app (op ⦋0⦌) v = functionSpaceVertexEquiv C D ((τ ≫ evalAtVertex v C) ≫ g) := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv]
    have hq : functionSpaceVertexEquiv Q ((ihom C).obj D) s₂ =
        familyToSquareVertex (τ ≫ (ihom Q).map g) := rfl
    rw [hq, familyToSquareVertex_evalAtVertex]
    exact congrArg (functionSpaceVertexEquiv C D) (by rw [Category.assoc, ihom_map_comp_evalAtVertex, Category.assoc])
  have hcomp_v (v : Q _⦋0⦌) :
      natTransComponent (natTransHom Hsq) v =
        eqToHom (congrArg mk (hv1 v)) ≫
        natTransWhiskerLeft (τ ≫ evalAtVertex v C) rfl rfl (natTransHom H) ≫
        eqToHom (congrArg mk (hv2 v).symm) := by
    rw [natTransComponent_natTransHom,
      natTransWhiskerLeft_natTransHom (τ ≫ evalAtVertex v C) rfl rfl H
        (homotopyPrecomp (τ ≫ evalAtVertex v C) H) rfl]
    have hedge : SSet.yonedaEquiv.symm (SliceClassification.homEdge Hsq v).edge =
        curry (homotopyPrecomp (τ ≫ evalAtVertex v C) H).h := by
      rw [SliceClassification.homEdge_yoneda]
      apply uncurry_injective
      rw [uncurry_natural_left]
      dsimp only [Hsq]
      rw [uncurry_curry, uncurry_curry]
      have hl := whiskerLeft_const_assoc_braid (A := C) (B := Q) v
      calc (C ◁ lift (SSet.const v) (𝟙 Δ[1])) ≫ (α_ C Q (Δ[1] : SSet.{u})).inv ≫
            ((β_ C Q).hom ▷ Δ[1]) ≫ (uncurry τ ▷ Δ[1]) ≫ H.h
          = ((C ◁ lift (SSet.const v) (𝟙 Δ[1])) ≫ (α_ C Q (Δ[1] : SSet.{u})).inv ≫
              ((β_ C Q).hom ▷ Δ[1])) ≫ (uncurry τ ▷ Δ[1]) ≫ H.h := by
              simp only [Category.assoc]
        _ = ((lift (SSet.const v) (𝟙 C) ≫ uncurry τ) ▷ Δ[1]) ≫ H.h := by
              rw [hl, ← Category.assoc, ← comp_whiskerRight]
        _ = ((τ ≫ evalAtVertex v C) ▷ Δ[1]) ≫ H.h := by
              rw [← comp_evalAtVertex]
    have hcomp_eq : homMk (SliceClassification.homEdge Hsq v) =
        eqToHom (congrArg mk (hv1 v)) ≫ natTransHom (homotopyPrecomp (τ ≫ evalAtVertex v C) H) ≫
          eqToHom (congrArg mk (hv2 v).symm) := by
      have haux : ∀ {a₁ a₂ b₁ b₂ : ((ihom C).obj D) _⦋0⦌} (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂)
          (ha : a₁ = a₂) (hb : b₁ = b₂), e₁.edge = e₂.edge →
          homMk e₁ = eqToHom (congrArg mk ha) ≫ homMk e₂ ≫ eqToHom (congrArg mk hb.symm) := by
        rintro a₁ _ b₁ _ e₁ e₂ rfl rfl he
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg homMk (Edge.ext he)
      exact haux (SliceClassification.homEdge Hsq v)
        (natTransEdge (homotopyPrecomp (τ ≫ evalAtVertex v C) H)) (hv1 v) (hv2 v)
        (SSet.yonedaEquiv.symm.injective (hedge.trans (Equiv.symm_apply_apply _ _).symm))
    exact hcomp_eq
  have hτf : (τ ≫ evalAtVertex (squareShapeVertex 1 1) C) ≫ f = f := by rw [hτ11, Category.id_comp]
  have hτg : (τ ≫ evalAtVertex (squareShapeVertex 1 1) C) ≫ g = g := by rw [hτ11, Category.id_comp]
  have h11_w : natTransWhiskerLeft (τ ≫ evalAtVertex (squareShapeVertex 1 1) C) rfl rfl (natTransHom H) =
      eqToHom (congrArg functorHomotopyObj hτf) ≫
      natTransWhiskerLeft (𝟙 C) (Category.id_comp f) (Category.id_comp g) (natTransHom H) ≫
      eqToHom (congrArg functorHomotopyObj hτg.symm) := by
    have haux : ∀ {k : C ⟶ C} (hk : k = 𝟙 C) (hf' : k ≫ f = f) (hg' : k ≫ g = g),
        natTransWhiskerLeft k rfl rfl (natTransHom H) =
        eqToHom (congrArg functorHomotopyObj hf') ≫
        natTransWhiskerLeft (𝟙 C) (Category.id_comp f) (Category.id_comp g) (natTransHom H) ≫
        eqToHom (congrArg functorHomotopyObj hg'.symm) := by
      rintro _ rfl hf' hg'
      obtain ⟨p1, q1, heq1⟩ := natTransWhiskerLeft_eq (𝟙 C) (f := f) (g := g) rfl rfl
      rw [heq1]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact haux hτ11 hτf hτg
  rw [hcomp_v (squareShapeVertex 0 0), hcomp_v (squareShapeVertex 1 1), h11_w] at hsm
  have hsm' := hasSquareMap_eqToHom hsm
    (congrArg mk (hv1 (squareShapeVertex 0 0)).symm) (congrArg mk (hv2 (squareShapeVertex 0 0)))
    (congrArg mk ((hv1 (squareShapeVertex 1 1)).trans (congrArg (functionSpaceVertexEquiv C D) hτf)).symm)
    (congrArg mk ((hv2 (squareShapeVertex 1 1)).trans (congrArg (functionSpaceVertexEquiv C D) hτg)))
  change HasSquareMap (functionSpaceVertexEquiv Q ((ihom C).obj D) s₁)
    (functionSpaceVertexEquiv Q ((ihom C).obj D) s₂) _ _
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using hsm'

private theorem natTransWhiskerLeft_involution {A B C : SSet.{u}} [C.Quasicategory]
    (h : A ⟶ B) {f : B ⟶ C} {hf : A ⟶ C} (heq : h ≫ f = hf)
    (u : functorHomotopyObj f ⟶ functorHomotopyObj f) (hu : u ≫ u = 𝟙 _) :
    natTransWhiskerLeft h heq heq u ≫ natTransWhiskerLeft h heq heq u = 𝟙 _ := by
  obtain ⟨p, q, hwl⟩ := natTransWhiskerLeft_eq h (f := f) (g := f) heq heq
  rw [hwl]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc, hu, CategoryTheory.Functor.map_id, Category.id_comp,
    eqToHom_trans, eqToHom_refl]

private theorem hasSquareMap_comp_loopSection {T D : SSet.{u}} [D.Quasicategory]
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t)
    {f g : T ⟶ D} (u : functorHomotopyObj f ⟶ functorHomotopyObj g) :
    HasSquareMap (familyToSquareVertex (f ≫ t)) (familyToSquareVertex (g ≫ t))
      (natTransWhiskerRight (loopFunctor t) rfl rfl u) u := by
  have : ((ihom T).obj D).Quasicategory := functorSimplicialSet_quasicategory T D
  have hm := hasSquareMap_comp_family u t
  have hev1 : t ≫ evalAtVertex (squareShapeVertex 1 1) D = 𝟙 D := ht.comp_evalAtVertex_one_one
  have hev0_a : (f ≫ t) ≫ evalAtVertex (squareShapeVertex 0 0) D = f ≫ loopFunctor t := by
    rw [Category.assoc]; rfl
  have hev0_b : (g ≫ t) ≫ evalAtVertex (squareShapeVertex 0 0) D = g ≫ loopFunctor t := by
    rw [Category.assoc]; rfl
  have hev1_a : (f ≫ t) ≫ evalAtVertex (squareShapeVertex 1 1) D = f := by
    rw [Category.assoc, hev1, Category.comp_id]
  have hev1_b : (g ≫ t) ≫ evalAtVertex (squareShapeVertex 1 1) D = g := by
    rw [Category.assoc, hev1, Category.comp_id]
  have h0' : natTransWhiskerRight (t ≫ evalAtVertex (squareShapeVertex 0 0) D)
      (Category.assoc f t _).symm (Category.assoc g t _).symm u =
      eqToHom (congrArg functorHomotopyObj hev0_a) ≫
      natTransWhiskerRight (loopFunctor t) rfl rfl u ≫
      eqToHom (congrArg functorHomotopyObj hev0_b.symm) := by
    obtain ⟨p1, q1, hw1⟩ := natTransWhiskerRight_eq (loopFunctor t) (f := f) (g := g) rfl rfl
    obtain ⟨p2, q2, hw2⟩ := natTransWhiskerRight_eq (t ≫ evalAtVertex (squareShapeVertex 0 0) D)
      (f := f) (g := g) (Category.assoc f t _).symm (Category.assoc g t _).symm
    rw [hw2, hw1]
    change eqToHom p2 ≫ (mapHomotopyCategory ((ihom T).map (loopFunctor t))).map u ≫ eqToHom q2 = _
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl
  have h1' : natTransWhiskerRight (t ≫ evalAtVertex (squareShapeVertex 1 1) D)
      (Category.assoc f t _).symm (Category.assoc g t _).symm u =
      eqToHom (congrArg functorHomotopyObj hev1_a) ≫ u ≫
      eqToHom (congrArg functorHomotopyObj hev1_b.symm) := by
    obtain ⟨p1, q1, hw1⟩ := natTransWhiskerRight_eq (𝟙 D)
      (f := f) (g := g) (Category.comp_id _) (Category.comp_id _)
    obtain ⟨p2, q2, hw2⟩ := natTransWhiskerRight_eq (t ≫ evalAtVertex (squareShapeVertex 1 1) D)
      (f := f) (g := g) (Category.assoc f t _).symm (Category.assoc g t _).symm
    have hid := natTransWhiskerRight_id_functor (Category.comp_id f) (Category.comp_id g) u
    rw [hw1] at hid
    rw [congrFun hw2]
    have hstep : ∀ {h : D ⟶ D} (hh : h = 𝟙 D)
        (p : functorHomotopyObj ((f ≫ t) ≫ evalAtVertex (squareShapeVertex 1 1) D) =
          (mapHomotopyCategory ((ihom T).map h)).obj (functorHomotopyObj f))
        (q : (mapHomotopyCategory ((ihom T).map h)).obj (functorHomotopyObj g) =
          functorHomotopyObj ((g ≫ t) ≫ evalAtVertex (squareShapeVertex 1 1) D)),
        eqToHom p ≫ (mapHomotopyCategory ((ihom T).map h)).map u ≫ eqToHom q =
        eqToHom (congrArg functorHomotopyObj hev1_a) ≫
          (eqToHom p1 ≫ (mapHomotopyCategory ((ihom T).map (𝟙 D))).map u ≫ eqToHom q1) ≫
          eqToHom (congrArg functorHomotopyObj hev1_b.symm) := by
      rintro _ rfl p q
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    dsimp only at hid
    rw [hstep hev1 p2 q2, hid]
  rw [h0', h1'] at hm
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using
    hasSquareMap_eqToHom hm
      (congrArg functorHomotopyObj hev0_a).symm
      (congrArg functorHomotopyObj hev0_b)
      (congrArg functorHomotopyObj hev1_a).symm
      (congrArg functorHomotopyObj hev1_b)

private theorem loopTower_swap_coherence {T D : SSet.{u}} [T.Quasicategory] [D.Quasicategory]
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t)
    {τ : T ⟶ (ihom Q).obj T} (hτ : IsLoopSection τ)
    (π : ℕ → (T ⟶ D))
    (α_nat : ∀ n, functorHomotopyObj (π n) ⟶ functorHomotopyObj (π (n + 1) ≫ loopFunctor t))
    (β : ∀ n, functorHomotopyObj (loopFunctor τ ≫ π n) ⟶ functorHomotopyObj (π n ≫ loopFunctor t))
    (hβ_sq : ∀ n, HasSquareMap (familyToSquareVertex (τ ≫ (ihom Q).map (π n)))
      (familyToSquareVertex (π n ≫ t)) (β n) (𝟙 (functorHomotopyObj (π n))))
    (hq_τ_loop : ∀ n, IsLoopSquare (functionSpaceVertexEquiv T D (loopFunctor τ ≫ π n))
      (functionSpaceVertexEquiv T D (π n)) (familyToSquareVertex (τ ≫ (ihom Q).map (π n))))
    (hq_t_loop : ∀ f : T ⟶ D, IsLoopSquare (functionSpaceVertexEquiv T D (f ≫ loopFunctor t))
      (functionSpaceVertexEquiv T D f) (familyToSquareVertex (f ≫ t)))
    (swap : functorHomotopyObj (loopFunctor t ≫ loopFunctor t) ⟶
      functorHomotopyObj (loopFunctor t ≫ loopFunctor t))
    (hswap_sq : HasSquareMap (familyToSquareVertex (t ≫ (ihom Q).map (loopFunctor t)))
      (familyToSquareVertex (loopFunctor t ≫ t)) swap (𝟙 (functorHomotopyObj (loopFunctor t))))
    (n : ℕ) :
    let Ω := loopFunctor t
    let Ω_T := loopFunctor τ
    natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm (α_nat n) ≫
      natTransWhiskerRight Ω rfl rfl (β (n + 1)) ≫
      natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
        (Category.assoc (π (n + 1)) Ω Ω).symm swap =
    β n ≫ natTransWhiskerRight Ω rfl rfl (α_nat n) := by
  intro Ω Ω_T
  have : ((ihom T).obj D).Quasicategory := functorSimplicialSet_quasicategory T D
  have : ((ihom D).obj D).Quasicategory := functorSimplicialSet_quasicategory D D
  have hRHS_step2 : HasSquareMap (familyToSquareVertex (π n ≫ t))
      (familyToSquareVertex ((π (n + 1) ≫ Ω) ≫ t))
      (natTransWhiskerRight Ω rfl rfl (α_nat n)) (α_nat n) :=
    hasSquareMap_comp_loopSection ht (α_nat n)
  have hRHS : HasSquareMap (familyToSquareVertex (τ ≫ (ihom Q).map (π n)))
      (familyToSquareVertex ((π (n + 1) ≫ Ω) ≫ t))
      (β n ≫ natTransWhiskerRight Ω rfl rfl (α_nat n)) (α_nat n) := by
    have hc := (hβ_sq n).comp hRHS_step2
    rwa [Category.id_comp] at hc
  have hLHS_1 : HasSquareMap (familyToSquareVertex (τ ≫ (ihom Q).map (π n)))
      (familyToSquareVertex (τ ≫ (ihom Q).map (π (n + 1) ≫ Ω)))
      (natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm (α_nat n))
      (α_nat n) := by
    have hm := hasSquareMap_postcomp_loopSection τ hτ.comp_evalAtVertex_one_one (α_nat n)
    rw [natTransWhiskerLeft_id_functor] at hm
    have h0' : natTransWhiskerLeft Ω_T rfl rfl (α_nat n) =
        natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm (α_nat n) ≫
        eqToHom (congrArg functorHomotopyObj (Category.assoc Ω_T (π (n + 1)) Ω)) := by
      obtain ⟨p1, q1, hw1⟩ := natTransWhiskerLeft_eq Ω_T (f := π n) (g := π (n + 1) ≫ Ω) rfl rfl
      obtain ⟨p2, q2, hw2⟩ := natTransWhiskerLeft_eq Ω_T (f := π n) (g := π (n + 1) ≫ Ω)
        rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm
      change (natTransWhiskerLeft Ω_T rfl rfl) (α_nat n) =
        (natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm) (α_nat n) ≫ _
      conv_lhs => rw [congrFun hw1]
      conv_rhs => rw [congrFun hw2]
      simp only [eqToHom_refl, Category.comp_id]
    change HasSquareMap _ _ (natTransWhiskerLeft Ω_T rfl rfl (α_nat n)) (α_nat n) at hm
    rw [h0'] at hm
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] using
      hasSquareMap_eqToHom hm rfl
        (congrArg functorHomotopyObj (Category.assoc Ω_T (π (n + 1)) Ω)).symm rfl rfl
  have hLHS_2 : HasSquareMap (familyToSquareVertex (τ ≫ (ihom Q).map (π (n + 1) ≫ Ω)))
      (familyToSquareVertex (π (n + 1) ≫ t ≫ (ihom Q).map Ω))
      (natTransWhiskerRight Ω rfl rfl (β (n + 1)))
      (𝟙 (functorHomotopyObj (π (n + 1) ≫ Ω))) := by
    have hsrc : ((ihom Q).map ((ihom T).map Ω)).app (op ⦋0⦌)
        (familyToSquareVertex (τ ≫ (ihom Q).map (π (n + 1)))) =
        familyToSquareVertex (τ ≫ (ihom Q).map (π (n + 1) ≫ Ω)) := by
      rw [familyToSquareVertex_post, Category.assoc, ← Functor.map_comp]
    have htgt : ((ihom Q).map ((ihom T).map Ω)).app (op ⦋0⦌)
        (familyToSquareVertex (π (n + 1) ≫ t)) =
        familyToSquareVertex (π (n + 1) ≫ t ≫ (ihom Q).map Ω) := by
      rw [familyToSquareVertex_post, Category.assoc]
    obtain ⟨p, q, hwr⟩ := natTransWhiskerRight_eq Ω
      (f := Ω_T ≫ π (n + 1)) (g := π (n + 1) ≫ Ω) rfl rfl
    have h1_eq : (mapHomotopyCategory ((ihom T).map Ω)).obj (functorHomotopyObj (π (n + 1))) =
        functorHomotopyObj (π (n + 1) ≫ Ω) :=
      congrArg mk (functionSpaceVertexEquiv_post (π (n + 1)) Ω)
    have h1_id : eqToHom h1_eq.symm ≫
        (mapHomotopyCategory ((ihom T).map Ω)).map (𝟙 (functorHomotopyObj (π (n + 1)))) ≫
        eqToHom h1_eq = 𝟙 (functorHomotopyObj (π (n + 1) ≫ Ω)) := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    rw [hwr, ← h1_id]
    exact hasSquareMap_map_cast ((ihom T).map Ω) (hβ_sq (n + 1)) hsrc htgt p q h1_eq.symm h1_eq
  have hLHS_3 : HasSquareMap (familyToSquareVertex (π (n + 1) ≫ t ≫ (ihom Q).map Ω))
      (familyToSquareVertex ((π (n + 1) ≫ Ω) ≫ t))
      (natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
        (Category.assoc (π (n + 1)) Ω Ω).symm swap)
      (𝟙 (functorHomotopyObj (π (n + 1) ≫ Ω))) := by
    have hsrc : ((ihom Q).map ((pre (π (n + 1))).app D)).app (op ⦋0⦌)
        (familyToSquareVertex (t ≫ (ihom Q).map Ω)) =
        familyToSquareVertex (π (n + 1) ≫ t ≫ (ihom Q).map Ω) :=
      familyToSquareVertex_pre (π (n + 1)) (t ≫ (ihom Q).map Ω)
    have htgt : ((ihom Q).map ((pre (π (n + 1))).app D)).app (op ⦋0⦌)
        (familyToSquareVertex (Ω ≫ t)) =
        familyToSquareVertex ((π (n + 1) ≫ Ω) ≫ t) := by
      rw [familyToSquareVertex_pre, Category.assoc]
    obtain ⟨p, q, hwl⟩ := natTransWhiskerLeft_eq (π (n + 1)) (f := Ω ≫ Ω) (g := Ω ≫ Ω)
      (Category.assoc (π (n + 1)) Ω Ω).symm (Category.assoc (π (n + 1)) Ω Ω).symm
    have h1_eq : (mapHomotopyCategory ((pre (π (n + 1))).app D)).obj (functorHomotopyObj Ω) =
        functorHomotopyObj (π (n + 1) ≫ Ω) :=
      congrArg mk (functionSpaceVertexEquiv_pre (π (n + 1)) Ω)
    have h1_id : eqToHom h1_eq.symm ≫
        (mapHomotopyCategory ((pre (π (n + 1))).app D)).map (𝟙 (functorHomotopyObj Ω)) ≫
        eqToHom h1_eq = 𝟙 (functorHomotopyObj (π (n + 1) ≫ Ω)) := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    rw [hwl, ← h1_id]
    exact hasSquareMap_map_cast ((pre (π (n + 1))).app D) hswap_sq hsrc htgt p q h1_eq.symm h1_eq
  have hLHS : HasSquareMap (familyToSquareVertex (τ ≫ (ihom Q).map (π n)))
      (familyToSquareVertex ((π (n + 1) ≫ Ω) ≫ t))
      (natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm (α_nat n) ≫
        natTransWhiskerRight Ω rfl rfl (β (n + 1)) ≫
        natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
          (Category.assoc (π (n + 1)) Ω Ω).symm swap)
      (α_nat n) := by
    have hc := hLHS_1.comp (hLHS_2.comp hLHS_3)
    rw [Category.id_comp, Category.comp_id] at hc
    exact hc
  exact (IsLoopSquare.existsUnique (hq_τ_loop n).toIsZeroSquare (hq_t_loop (π (n + 1) ≫ Ω)) (α_nat n)).unique
    hLHS hRHS

private theorem loopTower_twist_coherence {T D : SSet.{u}} [D.Quasicategory]
    (Ω : D ⟶ D) (Ω_T : T ⟶ T) (π : ℕ → (T ⟶ D))
    (α_nat : ∀ n, functorHomotopyObj (π n) ⟶ functorHomotopyObj (π (n + 1) ≫ Ω))
    (β : ∀ n, functorHomotopyObj (Ω_T ≫ π n) ⟶ functorHomotopyObj (π n ≫ Ω))
    (inv : functorHomotopyObj Ω ⟶ functorHomotopyObj Ω)
    (swap : functorHomotopyObj (Ω ≫ Ω) ⟶ functorHomotopyObj (Ω ≫ Ω))
    (hswap_inv : swap ≫ swap = 𝟙 _)
    (hswap_eq_Ωinv : swap = natTransWhiskerRight Ω rfl rfl inv)
    (hswap_eq_invΩ : swap = natTransWhiskerLeft Ω rfl rfl inv)
    (hβ_swap_coh : ∀ n,
      natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm (α_nat n) ≫
        natTransWhiskerRight Ω rfl rfl (β (n + 1)) ≫
        natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
          (Category.assoc (π (n + 1)) Ω Ω).symm swap =
      β n ≫ natTransWhiskerRight Ω rfl rfl (α_nat n))
    (n : ℕ) :
    let twist (m : ℕ) : functorHomotopyObj (π m ≫ Ω) ⟶ functorHomotopyObj (π m ≫ Ω) :=
      if Even m then 𝟙 _ else natTransWhiskerLeft (π m) rfl rfl inv
    β n ≫ twist n ≫ natTransWhiskerRight Ω rfl rfl (α_nat n) =
      natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm (α_nat n) ≫
      natTransWhiskerRight Ω rfl rfl (β (n + 1)) ≫
      natTransWhiskerRight Ω rfl rfl (twist (n + 1)) := by
  intro twist
  have : ((ihom T).obj D).Quasicategory := functorSimplicialSet_quasicategory T D
  have hwl_inv_right : natTransWhiskerRight Ω rfl rfl (natTransWhiskerLeft (π (n + 1)) rfl rfl inv) =
      natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
        (Category.assoc (π (n + 1)) Ω Ω).symm swap := by
    rw [hswap_eq_Ωinv]
    exact natTransWhiskerRight_natTransWhiskerLeft (π (n + 1)) Ω rfl rfl rfl rfl rfl rfl
      (Category.assoc (π (n + 1)) Ω Ω).symm (Category.assoc (π (n + 1)) Ω Ω).symm inv
  by_cases hn : Even n
  · have hn1 : ¬ Even (n + 1) := by
      rw [Nat.even_add_one, not_not]; exact hn
    dsimp only [twist]
    simp only [hn, hn1, ↓reduceIte, Category.id_comp]
    rw [hwl_inv_right]
    exact (hβ_swap_coh n).symm
  · have hn1 : Even (n + 1) := Nat.even_add_one.mpr hn
    dsimp only [twist]
    simp only [hn, hn1, ↓reduceIte, natTransWhiskerRight_id, Category.comp_id]
    have hinter : natTransWhiskerLeft (π n) rfl rfl inv ≫
        natTransWhiskerRight Ω rfl rfl (α_nat n) =
        natTransWhiskerRight Ω rfl rfl (α_nat n) ≫
        natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
          (Category.assoc (π (n + 1)) Ω Ω).symm swap := by
      have hi := (natTransWhisker_interchange (α_nat n) inv).symm
      have hcomp : natTransWhiskerLeft (π (n + 1) ≫ Ω) rfl rfl inv =
          natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
            (Category.assoc (π (n + 1)) Ω Ω).symm swap := by
        rw [hswap_eq_invΩ]
        exact natTransWhiskerLeft_comp_functor (π (n + 1)) Ω rfl rfl rfl rfl
          (Category.assoc (π (n + 1)) Ω Ω).symm (Category.assoc (π (n + 1)) Ω Ω).symm inv
      exact hi.trans (congrArg (natTransWhiskerRight Ω rfl rfl (α_nat n) ≫ ·) hcomp)
    have hsq_id :
        natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
          (Category.assoc (π (n + 1)) Ω Ω).symm swap ≫
        natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
          (Category.assoc (π (n + 1)) Ω Ω).symm swap = 𝟙 _ :=
      natTransWhiskerLeft_involution (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm swap hswap_inv
    calc β n ≫ natTransWhiskerLeft (π n) rfl rfl inv ≫ natTransWhiskerRight Ω rfl rfl (α_nat n)
        = (β n ≫ natTransWhiskerRight Ω rfl rfl (α_nat n)) ≫
            natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
              (Category.assoc (π (n + 1)) Ω Ω).symm swap := by
            rw [hinter, ← Category.assoc]
      _ = (natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm (α_nat n) ≫
            natTransWhiskerRight Ω rfl rfl (β (n + 1)) ≫
            natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
              (Category.assoc (π (n + 1)) Ω Ω).symm swap) ≫
            natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
              (Category.assoc (π (n + 1)) Ω Ω).symm swap :=
            congrArg (· ≫ _) (hβ_swap_coh n).symm
      _ = natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm (α_nat n) ≫
            natTransWhiskerRight Ω rfl rfl (β (n + 1)) ≫
            (natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
              (Category.assoc (π (n + 1)) Ω Ω).symm swap ≫
            natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
              (Category.assoc (π (n + 1)) Ω Ω).symm swap) := by
            simp only [Category.assoc]
      _ = natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm (α_nat n) ≫
            natTransWhiskerRight Ω rfl rfl (β (n + 1)) := by
            rw [hsq_id, Category.comp_id]

/-- Higher Algebra, Proposition 1.4.2.24 (stability part): for a pointed quasicategory `D`
admitting finite limits and any loop section `t` on `D`, the homotopy limit `T` of the loop tower
`⋯ → D → D` is a stable quasicategory. -/
theorem isStable_loopTower {D : SSet.{u}} [D.Quasicategory]
    (hD : IsPointed D) (hlim : AdmitsFiniteLimits D)
    {t : D ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D} (ht : IsLoopSection t) :
    IsStable (AmbientTower.towerHomotopyEqualizer
      (Functor.ofOpSequence (X := fun _ => D) (fun _ => loopFunctor t))) := by
  let Ω := loopFunctor t
  let Y := Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)
  let T := AmbientTower.towerHomotopyEqualizer Y
  have : ∀ n, (Y.obj (op n)).Quasicategory := fun _ => inferInstanceAs D.Quasicategory
  have : T.Quasicategory := quasicategory_towerHomotopyEqualizer Y
  have : T.op.Quasicategory := quasicategory_op
  have : ((ihom T).obj D).Quasicategory := functorSimplicialSet_quasicategory T D
  have hpD : AdmitsPullbacks D := fun p =>
    (admitsFiniteLimits_iff_exists_isLimitDiagram D).mp hlim (Λ[2, 2] : SSet.{u}) p
  have hT_pt : IsPointed T := isPointed_loopTower hD hpD ht
  have hT_pb : AdmitsPullbacks T := admitsPullbacks_loopTower hD hpD ht
  let π (n : ℕ) : T ⟶ D := loopTowerProj Ω n
  let α_map (n : ℕ) : T ⟶ (ihom J).obj D := loopTowerIso Ω n
  have h0 (n : ℕ) : α_map n ≫ evalAtVertex SSet.coherentIso.x₀ D = π n :=
    loopTowerIso_comp_ev0 Ω n
  have h1 (n : ℕ) : α_map n ≫ evalAtVertex SSet.coherentIso.x₁ D = π (n + 1) ≫ Ω :=
    loopTowerIso_comp_ev1 Ω n
  let α_nat (n : ℕ) : functorHomotopyObj (π n) ⟶ functorHomotopyObj (π (n + 1) ≫ Ω) :=
    natTransHom (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n)))
  obtain ⟨Ω_star, hΩ_star_π, hΩ_star_α, hΩ_star_eq⟩ :=
    categoricalEquivalences_levelwiseLoop hD hpD ht
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hT_pt (hasFiber_of_admitsPullbacks hT_pt hT_pb)
  let Ω_T : T ⟶ T := loopFunctor τ
  obtain ⟨inv, swap, hinv_iso, -, hswap_iso, hswap_inv, hswap_sq, hswap_eq_Ωinv, hswap_eq_invΩ⟩ :=
    doubleLoop_symmetry hD hlim ht
  -- Step 1: Each `π n` sends loop squares in `T` to loop squares in `D`.
  have hπ_eq (n : ℕ) : π n =
      pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
        Pi.π (fun m : ULift.{u} ℕ => Y.obj (op m.down)) ⟨n⟩ :=
    loopTowerProj_eq_pi Ω n
  have hπ_zero (n : ℕ) {z : T _⦋0⦌} (hz : IsZero T z) : IsZero D ((π n).app (op ⦋0⦌) z) := by
    obtain ⟨zD, hzD⟩ := hD
    have hlim_empty := ht.limitDiagrams_loopTower (K := ⊥_ SSet.{u}) ⟨zD, hzD⟩ hpD fun _ =>
      ⟨SSet.const zD, (initialIsInitial (C := SSet.{u})).hom_ext _ _, by
        change IsLimitDiagram (SSet.const zD : simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ D)
        rw [isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u})),
          SSet.comp_const, SSet.yonedaEquiv_const]; exact hzD.2⟩
    have hlim_z : IsLimitDiagram (SSet.const z : simplicialLeftCone (⊥_ SSet.{u}) ⟶ T) := by
      change IsLimitDiagram (SSet.const z : simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ T)
      rw [isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u})),
        SSet.comp_const, SSet.yonedaEquiv_const]; exact hz.2
    have hfin_n := (isLimitDiagram_iff_isFinal_of_isInitial (initialIsInitial (C := SSet.{u}))
      ((SSet.const z : simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ T) ≫ π n)).mp
      (by rw [hπ_eq n]; exact (hlim_empty.2 _).mp hlim_z n)
    rw [SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const] at hfin_n
    exact isZero_of_isFinal hzD hfin_n
  have hq_τ_loop (n : ℕ) :
      IsLoopSquare (functionSpaceVertexEquiv T D (Ω_T ≫ π n))
        (functionSpaceVertexEquiv T D (π n))
        (familyToSquareVertex (τ ≫ (ihom Q).map (π n))) := by
    have h00 : (τ ≫ (ihom Q).map (π n)) ≫ evalAtVertex (squareShapeVertex 0 0) D = Ω_T ≫ π n := by
      rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]; rfl
    have h11 : (τ ≫ (ihom Q).map (π n)) ≫ evalAtVertex (squareShapeVertex 1 1) D = π n := by
      rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hτ.comp_evalAtVertex_one_one,
        Category.id_comp]
    have h := isLoopSquare_familyToSquareVertex hpD (τ ≫ (ihom Q).map (π n)) fun x => by
      have hsq := hτ.isLoopSquare x
      have hpb_lim := (ht.limitDiagrams_loopTower hD hpD hpD).2
      have hev (v : Q _⦋0⦌) : ((τ ≫ (ihom Q).map (π n)) ≫ evalAtVertex v D).app (op ⦋0⦌) x =
          (π n).app (op ⦋0⦌) ((evalAtVertex v T).app (op ⦋0⦌) (τ.app (op ⦋0⦌) x)) := by
        rw [Category.assoc, ihom_map_comp_evalAtVertex]; rfl
      have hsymm : (functionSpaceVertexEquiv Q D).symm ((τ ≫ (ihom Q).map (π n)).app (op ⦋0⦌) x) =
          (functionSpaceVertexEquiv Q T).symm (τ.app (op ⦋0⦌) x) ≫ π n := by
        apply (functionSpaceVertexEquiv Q D).injective
        rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]; rfl
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rfl
      · rfl
      · change IsZero D (((τ ≫ (ihom Q).map (π n)) ≫ evalAtVertex (squareShapeVertex 1 0) D).app (op ⦋0⦌) x)
        rw [hev]; exact hπ_zero n hsq.one_zero
      · change IsZero D (((τ ≫ (ihom Q).map (π n)) ≫ evalAtVertex (squareShapeVertex 0 1) D).app (op ⦋0⦌) x)
        rw [hev]; exact hπ_zero n hsq.zero_one
      · rw [IsPullbackSquare, hsymm, ← Category.assoc]
        exact (hpb_lim _).mp hsq.isPullbackSquare n
    rwa [h00, h11] at h
  have hq_t_loop (f : T ⟶ D) :
      IsLoopSquare (functionSpaceVertexEquiv T D (f ≫ Ω))
        (functionSpaceVertexEquiv T D f)
        (familyToSquareVertex (f ≫ t)) := by
    have h00 : (f ≫ t) ≫ evalAtVertex (squareShapeVertex 0 0) D = f ≫ Ω := by
      rw [Category.assoc]; rfl
    have h11 : (f ≫ t) ≫ evalAtVertex (squareShapeVertex 1 1) D = f := by
      rw [Category.assoc, ht.comp_evalAtVertex_one_one, Category.comp_id]
    have h := isLoopSquare_familyToSquareVertex hpD (f ≫ t) fun x => by
      have hsq := ht.isLoopSquare (f.app (op ⦋0⦌) x)
      refine ⟨⟨rfl, ?_, hsq.one_zero, hsq.zero_one⟩, hsq.isPullbackSquare⟩
      change ((f ≫ t) ≫ evalAtVertex (squareShapeVertex 1 1) D).app (op ⦋0⦌) x = _
      rw [h11]
    rwa [h00, h11] at h
  -- Step 2: Canonical levelwise comparison isomorphisms `β n : Ω_T ≫ π n ≅ π n ≫ Ω`.
  have hβ_ex (n : ℕ) :
      ∃ β : functorHomotopyObj (Ω_T ≫ π n) ⟶ functorHomotopyObj (π n ≫ Ω),
        HasSquareMap (familyToSquareVertex (τ ≫ (ihom Q).map (π n)))
          (familyToSquareVertex (π n ≫ t)) β (𝟙 (functorHomotopyObj (π n))) ∧ IsIso β := by
    obtain ⟨β, hβ, -⟩ := IsLoopSquare.existsUnique (hq_τ_loop n).toIsZeroSquare (hq_t_loop (π n)) (𝟙 _)
    obtain ⟨βi, hβi, -⟩ := IsLoopSquare.existsUnique (hq_t_loop (π n)).toIsZeroSquare (hq_τ_loop n) (𝟙 _)
    refine ⟨β, hβ, ⟨βi, ?_, ?_⟩⟩
    · have h1' := hβ.comp hβi
      rw [Category.id_comp] at h1'
      exact (IsLoopSquare.existsUnique (hq_τ_loop n).toIsZeroSquare (hq_τ_loop n) (𝟙 _)).unique h1'
        (HasSquareMap.id (hq_τ_loop n).zero_zero (hq_τ_loop n).one_one)
    · have h1' := hβi.comp hβ
      rw [Category.id_comp] at h1'
      exact (IsLoopSquare.existsUnique (hq_t_loop (π n)).toIsZeroSquare (hq_t_loop (π n)) (𝟙 _)).unique h1'
        (HasSquareMap.id (hq_t_loop (π n)).zero_zero (hq_t_loop (π n)).one_one)
  choose β hβ_sq hβ_iso using hβ_ex
  -- Step 3: Key coherence equation with `swap`:
  -- `(Ω_T ◁ α_nat n) ≫ (β (n + 1) ▷ Ω) ≫ (π (n + 1) ◁ swap) = β n ≫ (α_nat n ▷ Ω)`.
  have hβ_swap_coh (n : ℕ) :
      natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm (α_nat n) ≫
        natTransWhiskerRight Ω rfl rfl (β (n + 1)) ≫
        natTransWhiskerLeft (π (n + 1)) (Category.assoc (π (n + 1)) Ω Ω).symm
          (Category.assoc (π (n + 1)) Ω Ω).symm swap =
      β n ≫ natTransWhiskerRight Ω rfl rfl (α_nat n) :=
    loopTower_swap_coherence ht hτ π α_nat β hβ_sq hq_τ_loop hq_t_loop swap hswap_sq n
  -- Step 4: Twist `β n` by `inv` on odd levels to get a coherent equivalence `Ω_T ≃ Ω_star`.
  have hΩ_star_π_Ω (n : ℕ) : Ω_star ≫ π (n + 1) ≫ Ω = (π (n + 1) ≫ Ω) ≫ Ω := by
    rw [← Category.assoc, hΩ_star_π (n + 1)]
  have hΩ_star_π_Ω' (n : ℕ) : (Ω_star ≫ π (n + 1)) ≫ Ω = (π (n + 1) ≫ Ω) ≫ Ω :=
    congrArg (· ≫ Ω) (hΩ_star_π (n + 1))
  have hΩ_star_whisker (n : ℕ) :
      natTransWhiskerLeft Ω_star rfl (Category.assoc Ω_star (π (n + 1)) Ω).symm (α_nat n) =
      eqToHom (congrArg functorHomotopyObj (hΩ_star_π n)) ≫
      natTransWhiskerRight Ω rfl rfl (α_nat n) ≫
      eqToHom (congrArg functorHomotopyObj (hΩ_star_π_Ω' n).symm) := by
    have hh : (Ω_star ▷ Δ[1]) ≫
        (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n))).h =
        (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n))).h ≫ Ω := by
      rw [homotopyCast_h]
      refine (coherentHomotopy_precomp_h Ω_star (α_map n)).trans ?_
      dsimp only [coherentHomotopy]
      rw [hΩ_star_α n, uncurry_natural_right]; simp only [Category.assoc]; rfl
    let Hpost : SSet.Homotopy (π n ≫ Ω) ((π (n + 1) ≫ Ω) ≫ Ω) :=
      homotopyPostcomp Ω (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n)))
    have hl := natTransWhiskerLeft_natTransHom Ω_star (hΩ_star_π n) (hΩ_star_π_Ω n)
      (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n))) Hpost hh.symm
    have hr := natTransWhiskerRight_natTransHom Ω rfl rfl
      (homotopyCast (h0 n) (h1 n) (coherentHomotopy (α_map n))) Hpost rfl
    have heq := hl.trans hr.symm
    obtain ⟨p1, q1, hw1⟩ := natTransWhiskerLeft_eq Ω_star (f := π n) (g := π (n + 1) ≫ Ω)
      rfl (Category.assoc Ω_star (π (n + 1)) Ω).symm
    obtain ⟨p2, q2, hw2⟩ := natTransWhiskerLeft_eq Ω_star (f := π n) (g := π (n + 1) ≫ Ω)
      (hΩ_star_π n) (hΩ_star_π_Ω n)
    rw [congrFun hw2] at heq
    rw [congrFun hw1]
    conv_rhs => rw [← heq]
    dsimp only [α_nat]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  let twist (n : ℕ) : functorHomotopyObj (π n ≫ Ω) ⟶ functorHomotopyObj (π n ≫ Ω) :=
    if Even n then 𝟙 _ else natTransWhiskerLeft (π n) rfl rfl inv
  have htwist_iso (n : ℕ) : IsIso (twist n) := by
    dsimp only [twist]
    split_ifs
    · infer_instance
    · obtain ⟨p, q, hwl⟩ := natTransWhiskerLeft_eq (π n) (f := Ω) (g := Ω) rfl rfl
      rw [hwl]
      have : IsIso ((mapHomotopyCategory ((pre (π n)).app D)).map inv) := Functor.map_isIso _ _
      infer_instance
  let u (n : ℕ) : functorHomotopyObj (Ω_T ≫ π n) ⟶ functorHomotopyObj (Ω_star ≫ π n) :=
    β n ≫ twist n ≫ eqToHom (congrArg functorHomotopyObj (hΩ_star_π n).symm)
  have hhom_Ω : AreHomotopic Ω_T Ω_star := by
    refine areHomotopic_into_loopTower hD hpD ht u (fun n => inferInstance) (fun n => ?_)
    change (β n ≫ twist n ≫ eqToHom (congrArg functorHomotopyObj (hΩ_star_π n).symm)) ≫
      natTransWhiskerLeft Ω_star rfl (Category.assoc Ω_star (π (n + 1)) Ω).symm (α_nat n) =
      natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm (α_nat n) ≫
      natTransWhiskerRight Ω rfl rfl
        (β (n + 1) ≫ twist (n + 1) ≫ eqToHom (congrArg functorHomotopyObj (hΩ_star_π (n + 1)).symm))
    rw [hΩ_star_whisker n, Category.assoc (β n), Category.assoc (twist n)]
    have hR_u : natTransWhiskerRight Ω rfl rfl
        (β (n + 1) ≫ twist (n + 1) ≫ eqToHom (congrArg functorHomotopyObj (hΩ_star_π (n + 1)).symm)) =
        natTransWhiskerRight Ω rfl rfl (β (n + 1)) ≫
        natTransWhiskerRight Ω rfl rfl (twist (n + 1)) ≫
        eqToHom (congrArg functorHomotopyObj (hΩ_star_π_Ω' n).symm) := by
      obtain ⟨p1, q1, hw1⟩ := natTransWhiskerRight_eq Ω
        (f := Ω_T ≫ π (n + 1)) (g := Ω_star ≫ π (n + 1)) rfl rfl
      obtain ⟨p2, q2, hw2⟩ := natTransWhiskerRight_eq Ω
        (f := Ω_T ≫ π (n + 1)) (g := π (n + 1) ≫ Ω) rfl rfl
      obtain ⟨p3, q3, hw3⟩ := natTransWhiskerRight_eq Ω
        (f := π (n + 1) ≫ Ω) (g := π (n + 1) ≫ Ω) rfl rfl
      rw [hw1, hw2, hw3]
      simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [hR_u]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    -- Strip the trailing `eqToHom` on both sides.
    suffices hcore : β n ≫ twist n ≫ natTransWhiskerRight Ω rfl rfl (α_nat n) =
        natTransWhiskerLeft Ω_T rfl (Category.assoc Ω_T (π (n + 1)) Ω).symm (α_nat n) ≫
        natTransWhiskerRight Ω rfl rfl (β (n + 1)) ≫
        natTransWhiskerRight Ω rfl rfl (twist (n + 1)) by
      have h' := congrArg (· ≫ eqToHom (congrArg functorHomotopyObj (hΩ_star_π_Ω' n).symm)) hcore
      simpa only [Category.assoc] using h'
    exact loopTower_twist_coherence Ω Ω_T π α_nat β inv swap hswap_inv hswap_eq_Ωinv
      hswap_eq_invΩ hβ_swap_coh n
  -- Step 5: `Ω_T` is a categorical equivalence; dualize to `Tᵒᵖ` to deduce `IsStable T`!
  have hΩ_T_eq : SSet.categoricalEquivalences Ω_T :=
    categoricalEquivalences_of_areHomotopic hhom_Ω.symm hΩ_star_eq
  obtain ⟨zT, hzT⟩ := hT_pt
  refine isStable_op_iff.mp ?_
  refine isStable_of_categoricalEquivalences_suspension
    ⟨_, (isZero_op_iff zT).mpr hzT⟩ ?_ hτ.isSuspensionSection_oppositeSection ?_
  · intro g
    obtain ⟨f, rfl⟩ := oppositeEdge_surjective g
    obtain ⟨σ, hσ, e⟩ := hasFiber_of_admitsPullbacks ⟨zT, hzT⟩ hT_pb f
    exact ⟨oppositeSquare σ, (isCofiberSequence_oppositeSquare_iff σ).mpr hσ,
      (squareTopEdge_oppositeSquare σ).trans (congrArg oppositeEdge e)⟩
  · rw [suspension_oppositeSection, SSet.categoricalEquivalences_op_iff]
    exact hΩ_T_eq

end HigherAlgebra.Spectra
