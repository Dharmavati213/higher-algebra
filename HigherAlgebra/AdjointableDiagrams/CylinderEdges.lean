module

public import HigherAlgebra.AdjointableDiagrams.CylinderFunctor
public import HigherAlgebra.AdjointableDiagrams.MarkedEdgeRange
public import HigherAlgebra.AdjointableDiagrams.CatInfinityStrictSquares
import HigherAlgebra.AdjointableDiagrams.CylinderCocartesianEdges
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# Cartesian cylinders of strictly commutative squares

The functor `cylinderFunctor` sends a strictly commutative square of ∞-categories to a map of
Cartesian cylinders. We determine its components. It follows that the map of cylinders is a map of
coCartesian fibrations exactly when the square is left adjointable.
-/

public section

open CategoryTheory EnrichedCategory HigherAlgebra.MarkedOver HigherAlgebra.SimplicialCategory
open HigherAlgebra.Quasicategories (LeftAdjointable)
open HigherAlgebra.CoherentNerve HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite
open HigherToposTheory.catInfinity (homPointEquiv homVertexEquiv)
open LeanFormalizations.Quasicategories SSet
open HigherAlgebra.Quasicategories
open scoped Simplicial

universe v u

namespace HigherAlgebra.MarkedOver.MarkedFibration

open AdjointableDiagrams

noncomputable section

private abbrev L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}

section

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- A subobject family sends a map of marked fibrations to its restriction. -/
theorem SubobjectFamily.homVertexEquiv_map (W : SubobjectFamily T) {Z Z' : MarkedFibration T}
    (v : (mappingSpace Z Z') _⦋0⦌) :
    homVertexEquiv (W.obj Z) (W.obj Z') ((W.map Z Z').app _ v) ≫ W.ι Z' =
      W.ι Z ≫ vertexMap v := by
  refine fullyFaithfulSSetULift.map_injective ((functionSpaceVertexEquiv _ _).injective ?_)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_comp_homInclusion Z Z')
    (op ⦋0⦌)) v
  have h₁ : (homInclusion Z.1 Z'.1).app (op ⦋0⦌) v.down =
      functionSpaceVertexEquiv _ _ (vertexMap v) := homInclusion_app_down v
  have h₂ : (L.map (homInclusion Z.1 Z'.1)).app (op ⦋0⦌) v =
      ULift.up (functionSpaceVertexEquiv _ _ (vertexMap v)) := congrArg ULift.up h₁
  have h₃ := catInfinity.homInclusion_app_vertex ((W.map Z Z').app _ v)
  refine Eq.trans ?_ (h.trans ?_)
  · refine ((congrArg (fun t ↦ ((ihom (L.obj (W.obj Z).1)).map
      (L.map (W.ι Z'))).app (op ⦋0⦌) t) h₃).trans ?_).symm
    exact (functionSpaceVertexEquiv_post _ _).trans (congrArg _ (L.map_comp _ _).symm)
  · refine (congrArg (fun t ↦ ((pre (L.map (W.ι Z))).app _).app (op ⦋0⦌)
      ((simplicialULiftExpComparison.{u, u + 1} _ _).app (op ⦋0⦌) t)) h₂).trans ?_
    refine (congrArg _ (simplicialULiftExpComparison_vertex _)).trans ?_
    exact (functionSpaceVertexEquiv_pre _ _).trans (congrArg _ (L.map_comp _ _).symm)

end

section

variable {A B E : Type v} [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
  [EnrichedCategory SSet.{u} E] (F : EnrichedFunctor SSet.{u} A B) (R₀ : B → A)
  (e : ∀ b : B, ForgetEnrichment.of SSet.{u} (F.obj (R₀ b)) ⟶ ForgetEnrichment.of SSet.{u} b)
  [∀ a b, IsIso (UniversalCounit.comparison F R₀ e a b)] (P : EnrichedFunctor SSet.{u} B E)

private theorem rightAdjoint_map_comp (b b' : B) :
    (UniversalCounit.rightAdjoint F R₀ e).map b b' ≫ F.map (R₀ b) (R₀ b') ≫
        P.map (F.obj (R₀ b)) (F.obj (R₀ b')) ≫ eHomWhiskerLeft SSet.{u}
          (ForgetEnrichment.of SSet.{u} (P.obj (F.obj (R₀ b)))) (P.forget.map (e b')) =
      P.map b b' ≫ eHomWhiskerRight SSet.{u} (P.forget.map (e b))
        (ForgetEnrichment.of SSet.{u} (P.obj b')) := by
  refine Eq.trans ?_ (UniversalCounit.eHomWhiskerRight_map P (e b) b')
  refine Eq.trans ?_ (congrArg (· ≫ _) (UniversalCounit.rightAdjointMap_comp_comparison F R₀ e b b'))
  refine Eq.trans (congrArg (_ ≫ _ ≫ ·) (UniversalCounit.eHomWhiskerLeft_map P _ (e b')).symm) ?_
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans (Category.assoc _ _ _).symm

end

section

variable {A A' C C' : SmallQuasicategory.{u}}

private theorem whiskerLeft_app (f : A'.1 ⟶ C'.1) (v : (A ⟶[SSet.{u + 1}] A') _⦋0⦌) :
    (eHomWhiskerLeft SSet.{u + 1} (quasicategoryObj A) (functorHom f)).app _ v =
      (homVertexEquiv A C').symm (homVertexEquiv A A' v ≫ f) := by
  obtain ⟨g, rfl⟩ := (homVertexEquiv A A').symm.surjective v
  rw [Equiv.apply_symm_apply]
  exact catInfinity.homVertexEquiv_symm_comp g f

private theorem whiskerRight_app (f : A.1 ⟶ C.1) (v : (C ⟶[SSet.{u + 1}] C') _⦋0⦌) :
    (eHomWhiskerRight SSet.{u + 1} (functorHom f) (quasicategoryObj C')).app _ v =
      (homVertexEquiv A C').symm (f ≫ homVertexEquiv C C' v) := by
  obtain ⟨g, rfl⟩ := (homVertexEquiv C C').symm.surjective v
  rw [Equiv.apply_symm_apply]
  exact catInfinity.homVertexEquiv_symm_comp f g

private theorem comp_eq_comp {f : A.1 ⟶ C.1} {f' : A'.1 ⟶ C'.1} {v : (A ⟶[SSet.{u + 1}] A') _⦋0⦌}
    {w : (C ⟶[SSet.{u + 1}] C') _⦋0⦌}
    (h : (eHomWhiskerLeft SSet.{u + 1} (quasicategoryObj A) (functorHom f')).app _ v =
      (eHomWhiskerRight SSet.{u + 1} (functorHom f) (quasicategoryObj C')).app _ w) :
    homVertexEquiv A A' v ≫ f' = f ≫ homVertexEquiv C C' w :=
  (homVertexEquiv A C').symm.injective ((whiskerLeft_app f' v).symm.trans (h.trans (whiskerRight_app f w)))

end

section

variable (G G' : FibrantArrow catInfinitySimplicial.{u})

variable {G G'} (v : (EnrichedCategory.Hom (V := SSet.{u + 1})
  (C := FibrantArrow.category catInfinitySimplicial.{u}) G G') _⦋0⦌)

/-- The map of Cartesian cylinders that belongs to a strictly commutative square. -/
@[expose]
def cylinderMap : (CartesianCylinder.cylinder G.toFunctor) ⟶
    (CartesianCylinder.cylinder G'.toFunctor) :=
  vertexMap (Z := cylinderObj G) (Z' := cylinderObj G') ((cylinderFunctor.map G G').app _ v)

/-- The map of cylinders is a map over the interval. -/
theorem cylinderMap_projection : cylinderMap v ≫ CartesianCylinder.projection _ =
    CartesianCylinder.projection _ :=
  vertexMap_comp (Z := cylinderObj G) (Z' := cylinderObj G') _

/-- The map of cylinders induces the functor between the targets. -/
theorem cylinderMap_toBase : cylinderMap v ≫ CartesianCylinder.toBase G'.toFunctor =
    CartesianCylinder.toBase G.toFunctor ≫
      homVertexEquiv G.tgt G'.tgt ((FibrantArrow.homTgt G G').app _ v) := by
  have := isIso_comparison.{u}
  have h := rightAdjoint_map_comp fiberInclusion.{u} cylinderObj cylinderCounit
    (FibrantArrow.tgtFunctor catInfinitySimplicial.{u}) G G'
  rw [cylinderCounit_tgt, cylinderCounit_tgt] at h
  have h₁ := comp_eq_comp (A := totalObj (cylinderObj G)) (A' := totalObj (cylinderObj G'))
    (C := G.tgt) (C' := G'.tgt) (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v)
  refine (congrArg (· ≫ _) ?_).trans h₁
  have h₂ := (total _ const_mem_degenerateEdges).homVertexEquiv_map (Z := cylinderObj G)
    (Z' := cylinderObj G') ((cylinderFunctor.map G G').app _ v)
  refine ((Category.comp_id _).symm.trans (h₂.trans (Category.id_comp _))).symm.trans ?_
  have h₃ : fiberInclusion.map (cylinderObj G) (cylinderObj G') ≫
      (FibrantArrow.tgtFunctor catInfinitySimplicial.{u}).map _ _ =
        (total _ const_mem_degenerateEdges).map _ _ := pullback.lift_snd _ _ _
  exact congrArg (homVertexEquiv (totalObj (cylinderObj G)) (totalObj (cylinderObj G')))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ (op ⦋0⦌))
      ((cylinderFunctor.map G G').app _ v)).symm

/-- The map of cylinders induces the functor between the sources on the fibers over `1`. -/
theorem fiberMap_cylinderMap :
    CartesianCylinder.fiberMap (cylinderMap v) (cylinderMap_projection v) ≫
        CartesianCylinder.toLabel G'.toFunctor =
      CartesianCylinder.toLabel G.toFunctor ≫
        homVertexEquiv G.src G'.src ((FibrantArrow.homSrc G G').app _ v) := by
  have := isIso_comparison.{u}
  have h := rightAdjoint_map_comp fiberInclusion.{u} cylinderObj cylinderCounit
    (FibrantArrow.srcFunctor catInfinitySimplicial.{u}) G G'
  rw [cylinderCounit_src, cylinderCounit_src] at h
  have h₁ := comp_eq_comp (A := fiberOne (cylinderObj G)) (A' := fiberOne (cylinderObj G'))
    (C := G.src) (C' := G'.src) (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v)
  refine (congrArg (· ≫ _) ?_).trans h₁
  let W := fiber _ const_mem_degenerateEdges.{u} (stdSimplex.obj₀Equiv.symm 1)
  have h₂ := W.homVertexEquiv_map (Z := cylinderObj G)
    (Z' := cylinderObj G') ((cylinderFunctor.map G G').app _ v)
  have := W.mono_ι (cylinderObj G')
  have h₃ : fiberInclusion.map (cylinderObj G) (cylinderObj G') ≫
      (FibrantArrow.srcFunctor catInfinitySimplicial.{u}).map _ _ =
        (fiber _ const_mem_degenerateEdges (stdSimplex.obj₀Equiv.symm 1)).map _ _ :=
    pullback.lift_fst _ _ _
  have h₄ := congrArg (homVertexEquiv (fiberOne (cylinderObj G)) (fiberOne (cylinderObj G')))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ (op ⦋0⦌))
      ((cylinderFunctor.map G G').app _ v)).symm
  refine Eq.trans ?_ h₄
  refine (cancel_mono (W.ι (cylinderObj G'))).1 ?_
  exact (pullback.lift_fst _ _ _).trans h₂.symm

/-- The map of Cartesian cylinders of a strictly commutative square is a map of coCartesian
fibrations if and only if the square is left adjointable. -/
theorem isCocartesianMap_cylinderMap_iff
    (w : G.toFunctor ≫ homVertexEquiv G.tgt G'.tgt ((FibrantArrow.homTgt G G').app _ v) =
      homVertexEquiv G.src G'.src ((FibrantArrow.homSrc G G').app _ v) ≫ G'.toFunctor) :
    IsCocartesianMap (CartesianCylinder.projection G.toFunctor)
        (CartesianCylinder.projection G'.toFunctor) (cylinderMap v) ↔
      LeftAdjointable (eqToIso (congrArg functorHomotopyObj w)) := by
  rw [CartesianCylinder.leftAdjointable_iff_of_comp_eq (m := cylinderMap v)
    (cylinderMap_toBase v) (fiberMap_cylinderMap v) w]
  refine ⟨fun h ↦ ⟨h.source, h.target, fun e _ ↦ h.map_edge e⟩, fun h ↦ ⟨h.1, h.2.1, fun e he ↦ ?_⟩⟩
  obtain hs | ⟨s, hs⟩ := stdSimplex_one_edge_eq_id_or_const
    (e ≫ CartesianCylinder.projection G.toFunctor)
  · exact h.2.2 e hs he
  · exact (comp_vertexMap_mem (Z := cylinderObj G) (Z' := cylinderObj G')
      ((cylinderFunctor.map G G').app _ v) (e := e) ⟨⟨_, hs.symm⟩, he⟩).2

/-- The image of a strictly commutative square under the coherent nerve of `cylinderFunctor` comes
from the ∞-category of coCartesian fibrations if and only if the square is left adjointable. -/
theorem map_cylinderFunctor_mem_range_iff
    (s : (simplicialNerveFunctor.obj (FibrantArrow.category catInfinitySimplicial.{u})) _⦋1⦌)
    (w : (squareSource s).toFunctor ≫ squareTgt s = squareSrc s ≫ (squareTarget s).toFunctor) :
    (simplicialNerveFunctor.map cylinderFunctor.{u}).app _ s ∈
        Set.range ((simplicialNerveFunctor.map forgetCocartesian).app (op ⦋1⦌)) ↔
      LeftAdjointable (eqToIso (congrArg functorHomotopyObj w)) :=
  (mem_range_forgetCocartesian_iff _).trans
    (isCocartesianMap_cylinderMap_iff (G := squareSource s) (G' := squareTarget s)
      (arrow s 0 1 (by decide)) w)

end

end

end HigherAlgebra.MarkedOver.MarkedFibration
