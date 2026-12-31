module

public import HASpec.Ch02.S03.S03.I006
import HigherAlgebra.Operad.NaturalPreoperad
import HigherAlgebra.Quasicategory.UndercategoryIdentity
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad Limits Opposite SSet
open HigherToposTheory (isCartesianEdge_of_isIso isCocartesianEdge_of_isPullback
  quasicategory_simplicialOvercategory simplicialUndercategoryProjection)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Definition 2.3.3.6. The identity satisfies both approximation
conditions. A categorical fibration satisfying either condition also satisfies
its general form, by factoring through the identity of the source. -/
theorem operadApproximation : HASpec.operadApproximation.{u} := by
  unfold HASpec.operadApproximation
  intro inert active ρ isOperad inertEdge activeEdge localEdge cond₁ cond₂ weak₂
    approx weak general generalWeak O _ p hp
  have fib : IsCategoricalFibration (𝟙 O) := by
    intro A B i _ _
    infer_instance
  -- The operad lifts of the inert projections remain coCartesian after base change.
  have first : cond₁ p (𝟙 O) := by
    intro c N hc i
    have hi := FinitePointed.isInert_ρ N i
    obtain ⟨y, e, he, hco⟩ := hp.1 N _ (ρ N i) hi c hc
    have h := (symm_edge_comp_eq_nerveEdge_iff (p := p) e (ρ N i)).2 he
    refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, h, ?_, ?_⟩
    · apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq, yonedaEquiv_const]
    · apply isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _)
      rw [pullback.lift_fst]
      exact hco
    · rw [Category.comp_id]
      exact ⟨⟨N, _, ρ N i, h, hi⟩, hco⟩
  have strong : approx p (𝟙 O) :=
    ⟨fib, first, fun _ α hα _ ↦ ⟨α, hα, Category.comp_id _, isCartesianEdge_of_isIso _ _⟩⟩
  have weakId : weak p (𝟙 O) := by
    refine ⟨fib, first, ?_⟩
    intro c OverC OverFC overF α Underα PBase E
    have : OverFC.Quasicategory := quasicategory_simplicialOvercategory _
    have : IsIso overF := by
      change IsIso (𝟙 OverC)
      infer_instance
    -- The pullback is the undercategory at α. Its identity projects to an inert edge.
    let π := pullback.snd overF
      (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) α))
    apply Quasicategory.isWeaklyContractible_fullSubcategory_of_contains_identity α π
    intro a ha
    change inertEdge p (_ ≫ (HigherToposTheory.simplicialUndercategoryVertexEquiv
      (SSet.const (X := Δ[0]) α) (π.app (op ⦋0⦌) a)).val ≫ _)
    rw [ha, SSet.const_comp]
    erw [SSet.comp_const]
    exact (marked_naturalPreoperad p).le (Or.inr ⟨_, rfl⟩)
  have extend (C : SSet.{u}) [C.Quasicategory] (f : C ⟶ O) :
      (approx p f → general p f) ∧ (weak p f → generalWeak p f) :=
    ⟨fun h ↦ ⟨C, inferInstance, 𝟙 C, f, Category.id_comp _, IsCategoricalEquivalence.id _, h⟩,
      fun h ↦ ⟨C, inferInstance, 𝟙 C, f, Category.id_comp _, IsCategoricalEquivalence.id _, h⟩⟩
  exact ⟨strong, weakId, (extend O _).1 strong, (extend O _).2 weakId, extend⟩

end HABook
