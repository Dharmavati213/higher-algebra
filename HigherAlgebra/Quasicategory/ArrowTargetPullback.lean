module

public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter7.HypercoverFiniteRefinement
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Quasicategories.RepresentedMorphisms

/-!
# Families of arrows with a prescribed target

Let `g : D ⟶ A` be a functor of quasicategories. The pullback of `Fun(Δ¹, A) ⟶ A`, the evaluation
at the target, along `g` has as objects the pairs of an object `d` of `D` and an arrow `a ⟶ g(d)`
of `A`. HigherToposTheory calls it `arrowTargetPullback g`.

A cylinder `K ⊗ Δ[1] ⟶ A` is the same as a family of arrows of `A` that is parametrized by `K`. The
maps `rcurry` and `runcurry` of HigherToposTheory give this correspondence.

A map from `K` to this pullback is a map `b : K ⟶ D` together with a cylinder `K ⊗ Δ[1] ⟶ A` that
ends at `b ≫ g`. The map is `liftCylinder`. An edge of the pullback is an equivalence if and only if
the edge of its sources and its edge in `D` are equivalences. So a homotopy between two maps to the
pullback can be given by a compatible pair of cylinders.
-/

@[expose] public noncomputable section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite
  HigherToposTheory
open HigherToposTheory.HypercoverFiniteRefinement (rcurry rcurry_runcurry runcurry
  runcurry_comp_left runcurry_rcurry)
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A D K K' : SSet.{u}}

/-- The family of arrows of a cylinder is natural in the parameter. -/
theorem comp_rcurry (f : K' ⟶ K) (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) :
    f ≫ rcurry H = rcurry (f ▷ (Δ[1] : SSet.{u}) ≫ H) := by
  rw [← rcurry_runcurry (f ≫ _), runcurry_comp_left, runcurry_rcurry]

/-- The cylinder of a family of arrows starts at the sources of the arrows. -/
theorem ι₀_runcurry (m : K ⟶ (ihom (Δ[1] : SSet.{u})).obj A) :
    SSet.ι₀ ≫ runcurry m = m ≫ arrowEndpoint A 0 := by
  refine Eq.trans ?_ (comp_evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) m).symm
  rw [runcurry, ← Category.assoc]
  rfl

/-- The cylinder of a family of arrows ends at the targets of the arrows. -/
theorem ι₁_runcurry (m : K ⟶ (ihom (Δ[1] : SSet.{u})).obj A) :
    SSet.ι₁ ≫ runcurry m = m ≫ arrowEndpoint A 1 := by
  refine Eq.trans ?_ (comp_evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) m).symm
  rw [runcurry, ← Category.assoc]
  rfl

/-- The sources of the arrows of a cylinder are the start of the cylinder. -/
theorem rcurry_arrowEndpoint_zero (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) :
    rcurry H ≫ arrowEndpoint A 0 = SSet.ι₀ ≫ H := by
  rw [← ι₀_runcurry, runcurry_rcurry]

/-- The targets of the arrows of a cylinder are the end of the cylinder. -/
theorem rcurry_arrowEndpoint_one (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) :
    rcurry H ≫ arrowEndpoint A 1 = SSet.ι₁ ≫ H := by
  rw [← ι₁_runcurry, runcurry_rcurry]

/-- The arrow of a cylinder at a vertex is the component of the cylinder at this vertex. -/
theorem rcurry_app (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) (k : K _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv _ A).symm ((rcurry H).app (op ⦋0⦌) k) =
      intervalEdge k ≫ H := by
  rw [rcurry, curry_vertex, ← Category.assoc]
  rfl

/-- The endpoints of a component of a cylinder are the values of the ends of the cylinder. -/
theorem app_intervalEdge (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) (k : K _⦋0⦌) (i : Fin 2) :
    (intervalEdge k ≫ H).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
      (lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H).app (op ⦋0⦌) k := by
  refine congrArg (H.app (op ⦋0⦌)) (Prod.ext ?_ ?_)
  · change (SSet.const k : (Δ[1] : SSet.{u}) ⟶ K).app (op ⦋0⦌) _ = k
    simp
  · change _ = (SSet.const _ : K ⟶ (Δ[1] : SSet.{u})).app (op ⦋0⦌) k
    rw [SSet.const_app]
    simp
    rfl

/-- The interval at a vertex, followed by a map of the parameter, is the interval at the image. -/
theorem intervalEdge_whiskerRight (f : K' ⟶ K) (k : K' _⦋0⦌) :
    intervalEdge k ≫ f ▷ (Δ[1] : SSet.{u}) = intervalEdge (f.app (op ⦋0⦌) k) := by
  rw [intervalEdge, lift_whiskerRight, SSet.const_comp, intervalEdge]

variable [A.Quasicategory] [D.Quasicategory] (g : D ⟶ A)

/-- The pullback of the target evaluation along a functor of quasicategories is a quasicategory. -/
theorem quasicategory_arrowTargetPullback : (arrowTargetPullback g).Quasicategory := by
  have := (isCartesianFibration_arrowTargetPullbackSource g).1
  exact SSet.quasicategory_of_innerFibration (arrowTargetPullbackSource g)

private theorem isEquivalenceEdge_iff_isIso {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsEquivalenceEdge e ↔ IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv e))) :=
  Quasicategories.Represents.isEquivalenceEdge_iff ⟨_, Equiv.symm_apply_apply _ _, rfl⟩

/-- An edge of the pullback is an equivalence exactly when the edge of its sources and the edge of
its objects of `D` are equivalences. -/
theorem isEquivalenceEdge_arrowTargetPullback_iff (e : (Δ[1] : SSet.{u}) ⟶ arrowTargetPullback g) :
    IsEquivalenceEdge e ↔ IsEquivalenceEdge (e ≫ arrowTargetPullbackSource g) ∧
      IsEquivalenceEdge (e ≫ pullback.snd _ _) := by
  have := quasicategory_arrowTargetPullback g
  have := (isCartesianFibration_arrowTargetPullbackSource g).1
  rw [isEquivalenceEdge_iff_isIso (e ≫ pullback.snd _ _),
    ← isCartesianEdge_arrowTargetPullbackSource_iff, isEquivalenceEdge_iff_isIso e,
    isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowTargetPullbackSource g), and_comm]
  refine and_congr (Iff.symm ?_) (iff_of_eq (congrArg (IsCartesianEdge _) ?_))
  · refine Quasicategories.Represents.isEquivalenceEdge_iff ⟨_, (Equiv.symm_apply_eq _).2 ?_, rfl⟩
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]
  · exact Equiv.symm_apply_apply _ _

/-- A property of the vertices of `K × Δ¹` can be checked at the two ends. -/
theorem forall_vertex_cylinder {p : (K ⊗ (Δ[1] : SSet.{u})) _⦋0⦌ → Prop}
    (h₀ : ∀ k, p ((SSet.ι₀ : K ⟶ _).app (op ⦋0⦌) k))
    (h₁ : ∀ k, p ((SSet.ι₁ : K ⟶ _).app (op ⦋0⦌) k)) (v) : p v := by
  obtain ⟨k, s⟩ := v
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective s
  fin_cases i
  · exact h₀ k
  · exact h₁ k

/-- A cylinder whose components are equivalences is a homotopy between its ends. -/
theorem areHomotopic_of_isEquivalenceEdge (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ A)
    (h : ∀ k, IsEquivalenceEdge (intervalEdge k ≫ H)) :
    AreHomotopic (SSet.ι₀ ≫ H) (SSet.ι₁ ≫ H) := by
  let H' : SSet.Homotopy (SSet.ι₀ ≫ H) (SSet.ι₁ ≫ H) :=
    { h := H, h₀ := rfl, h₁ := rfl
      rel := ((SSet.Subcomplex.isInitialBot (X := K)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  exact SliceClassification.areHomotopic_of_homotopy H' fun k ↦
    (Localization.isEquivalenceEdge_iff_homEdge H' k).1 (h k)

/-- The exchange of the two parameters of a cylinder of cylinders. -/
def exchangeCylinders (K : SSet.{u}) :
    (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- A cylinder of families of arrows has equivalences as components if the corresponding cylinder of
cylinders has. -/
theorem isEquivalenceEdge_comp_rcurry {H : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ A}
    (h : ∀ k, IsEquivalenceEdge (intervalEdge k ≫ H)) (k : K _⦋0⦌) :
    IsEquivalenceEdge (intervalEdge k ≫ rcurry (exchangeCylinders K ≫ H)) := by
  refine (isEquivalenceEdge_iff_pointwise _).2 fun s ↦ ?_
  have := h (k, s)
  rw [comp_rcurry, rcurry, uncurry_curry]
  simp only [← Category.assoc] at this ⊢
  exact this

/-- Homotopic cylinders give homotopic families of arrows. -/
theorem areHomotopic_rcurry {a b : K ⊗ (Δ[1] : SSet.{u}) ⟶ A} (h : AreHomotopic a b) :
    AreHomotopic (rcurry a) (rcurry b) := by
  obtain ⟨β, hβ⟩ := h.exists_homotopy
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) A
  have e₀ : SSet.ι₀ ≫ rcurry (exchangeCylinders K ≫ β.h) = rcurry a := by
    rw [comp_rcurry, ← Category.assoc]
    exact congrArg rcurry β.h₀
  have e₁ : SSet.ι₁ ≫ rcurry (exchangeCylinders K ≫ β.h) = rcurry b := by
    rw [comp_rcurry, ← Category.assoc]
    exact congrArg rcurry β.h₁
  rw [← e₀, ← e₁]
  exact areHomotopic_of_isEquivalenceEdge _ (isEquivalenceEdge_comp_rcurry fun k ↦
    (Localization.isEquivalenceEdge_iff_homEdge β k).2 (hβ k))

section

omit [A.Quasicategory] [D.Quasicategory]
variable {g}

/-- The map to the pullback that is given by a cylinder in `A` and a map to `D`. -/
def liftCylinder (a : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) (b : K ⟶ D) (w : SSet.ι₁ ≫ a = b ≫ g) :
    K ⟶ arrowTargetPullback g :=
  pullback.lift (rcurry a) b ((rcurry_arrowEndpoint_one a).trans w)

variable {a : K ⊗ (Δ[1] : SSet.{u}) ⟶ A} {b : K ⟶ D} (w : SSet.ι₁ ≫ a = b ≫ g)

/-- The arrows of the map that is given by a cylinder. -/
@[reassoc]
theorem liftCylinder_fst : liftCylinder a b w ≫ pullback.fst _ _ = rcurry a :=
  pullback.lift_fst _ _ _

/-- The part in `D` of the map that is given by a cylinder. -/
@[reassoc]
theorem liftCylinder_snd : liftCylinder a b w ≫ pullback.snd _ _ = b :=
  pullback.lift_snd _ _ _

/-- The sources of the arrows of the map that is given by a cylinder. -/
@[reassoc]
theorem liftCylinder_source : liftCylinder a b w ≫ arrowTargetPullbackSource g = SSet.ι₀ ≫ a := by
  rw [arrowTargetPullbackSource, liftCylinder_fst_assoc, rcurry_arrowEndpoint_zero]

/-- Two maps to the pullback are equal if they have the same cylinder and the same part in `D`. -/
theorem hom_ext_arrowTargetPullback {m m' : K ⟶ arrowTargetPullback g}
    (h : runcurry (m ≫ pullback.fst _ _) = runcurry (m' ≫ pullback.fst _ _))
    (h' : m ≫ pullback.snd _ _ = m' ≫ pullback.snd _ _) : m = m' := by
  refine pullback.hom_ext ?_ h'
  rw [← rcurry_runcurry (m ≫ _), h, rcurry_runcurry]

/-- The cylinder of a map to the pullback ends at the image of its part in `D`. -/
theorem ι₁_runcurry_fst (m : K ⟶ arrowTargetPullback g) :
    SSet.ι₁ ≫ runcurry (m ≫ pullback.fst _ _) = (m ≫ pullback.snd _ _) ≫ g := by
  rw [ι₁_runcurry, Category.assoc, pullback.condition, Category.assoc]

/-- Every map to the pullback is given by its cylinder and its part in `D`. -/
theorem liftCylinder_runcurry (m : K ⟶ arrowTargetPullback g) :
    liftCylinder (runcurry (m ≫ pullback.fst _ _)) (m ≫ pullback.snd _ _)
      (ι₁_runcurry_fst m) = m :=
  pullback.hom_ext ((liftCylinder_fst _).trans (rcurry_runcurry _))
    (liftCylinder_snd _)

/-- Precomposition of the map that is given by a cylinder. -/
theorem comp_liftCylinder (f : K' ⟶ K) :
    f ≫ liftCylinder a b w = liftCylinder (f ▷ (Δ[1] : SSet.{u}) ≫ a) (f ≫ b) (by
      rw [Category.assoc, ← w]; rfl) := by
  apply pullback.hom_ext
  · rw [Category.assoc, liftCylinder_fst, liftCylinder_fst, comp_rcurry]
  · rw [Category.assoc, liftCylinder_snd, liftCylinder_snd]

end

/-- A compatible pair of cylinders, in `A` and in `D`, is a homotopy between two maps to the
pullback, if its components at the sources and in `D` are equivalences. -/
theorem areHomotopic_liftCylinder {S : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ A}
    {T : K ⊗ (Δ[1] : SSet.{u}) ⟶ D} (w : SSet.ι₁ ≫ S = T ≫ g)
    (hS : ∀ k, IsEquivalenceEdge (intervalEdge k ≫ SSet.ι₀ ≫ S))
    (hT : ∀ k, IsEquivalenceEdge (intervalEdge k ≫ T)) :
    AreHomotopic (SSet.ι₀ ≫ liftCylinder S T w) (SSet.ι₁ ≫ liftCylinder S T w) := by
  have := quasicategory_arrowTargetPullback g
  refine areHomotopic_of_isEquivalenceEdge _ fun k ↦ ?_
  rw [isEquivalenceEdge_arrowTargetPullback_iff, Category.assoc, liftCylinder_source,
    Category.assoc, liftCylinder_snd]
  exact ⟨hS k, hT k⟩

end HigherAlgebra.Quasicategory
