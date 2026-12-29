module

public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter7.PointedObjects
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import HigherToposTheory.Chapter2.CovariantBaseChangeEquivalence
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.Comma
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# Adjoining a disjoint basepoint

For HA 1.4.2.19 and 1.4.2.21, we need the left adjoint to the projection
from pointed objects. Over a vertex `x`, compare the category of arrows into
the forgetful functor to the category of cocones on `x` and a fixed final vertex.
The comparison preserves the apex in the original category.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.PointedObjects

variable {C : SSet.{u}}

/-- A cocone on two vertices is a pair of arrows with a common target. -/
private theorem pair_pullback (q : ULift.{u} Bool → ((Δ[0] : SSet.{u}) ⟶ C)) :
    ∃ (l : simplicialUndercategory (Sigma.desc q) ⟶ simplicialUndercategory (q ⟨false⟩))
      (r : simplicialUndercategory (Sigma.desc q) ⟶ simplicialUndercategory (q ⟨true⟩)),
        IsPullback l r (simplicialUndercategoryProjection (q ⟨false⟩))
          (simplicialUndercategoryProjection (q ⟨true⟩)) ∧
        l ≫ simplicialUndercategoryProjection (q ⟨false⟩) =
          simplicialUndercategoryProjection (Sigma.desc q) := by
  let leg (i : ULift.{u} Bool) := simplicialUndercategoryChange (r := q i)
    (Sigma.desc q) (Sigma.ι (fun _ : ULift.{u} Bool => (Δ[0] : SSet.{u})) i) (𝟙 C)
      (by rw [Category.comp_id, Sigma.ι_comp_desc])
  have proj (i : ULift.{u} Bool) : leg i ≫ simplicialUndercategoryProjection (q i) =
      simplicialUndercategoryProjection (Sigma.desc q) := by
    unfold leg
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  refine ⟨leg ⟨false⟩, leg ⟨true⟩, ?_, proj _⟩
  have h := (proj ⟨false⟩).trans (proj ⟨true⟩).symm
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ h) fun s => ?_)
  let e := simplicialUndercategoryCoproductHomEquiv
    (B := fun _ : ULift.{u} Bool => (Δ[0] : SSet.{u})) q s.pt
  let legs : ∀ i : ULift.{u} Bool, s.pt ⟶ simplicialUndercategory (q i) := by
    rintro ⟨_ | _⟩
    · exact s.fst
    · exact s.snd
  let z : { w : (s.pt ⟶ C) × (∀ i, s.pt ⟶ simplicialUndercategory (q i)) //
      ∀ i, w.2 i ≫ simplicialUndercategoryProjection (q i) = w.1 } :=
    ⟨(s.fst ≫ simplicialUndercategoryProjection (q ⟨false⟩), legs), by
      rintro ⟨_ | _⟩
      · rfl
      · exact s.condition.symm⟩
  have fac (i : ULift.{u} Bool) : e.symm z ≫ leg i = legs i := by
    refine (simplicialUndercategoryCoproductHomEquiv_apply_snd q (e.symm z) i).symm.trans ?_
    exact congrArg (fun w => w.val.2 i) (e.apply_symm_apply z)
  refine ⟨e.symm z, fac ⟨false⟩, fac ⟨true⟩, fun {m} hm hn => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · refine (simplicialUndercategoryCoproductHomEquiv_apply_fst q m).trans ?_
    change m ≫ simplicialUndercategoryProjection (Sigma.desc q) = s.fst ≫ _
    rw [← proj ⟨false⟩, ← Category.assoc]
    exact congrArg (fun k => k ≫ simplicialUndercategoryProjection (q ⟨false⟩)) hm
  · funext i
    refine (simplicialUndercategoryCoproductHomEquiv_apply_snd q m i).trans ?_
    rcases i with ⟨_ | _⟩
    · exact hm
    · exact hn

variable [C.Quasicategory] {t : C _⦋0⦌}

private theorem comma_leftFibration (x : C _⦋0⦌) :
    IsLeftFibration (pullback.snd (simplicialUndercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) (pointedObjectsTarget C)) :=
  (isLeftFibration_iff_leftFibrations _).mpr
    (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback
      (IsPullback.of_hasPullback _ _) ((isLeftFibration_iff_leftFibrations _).mp
        (isLeftFibration_simplicialUndercategoryProjection _)))

/-- Cocones on the pair `(x,t)` are equivalent over `C` to arrows from `x`
to the underlying object of a pointed object. -/
theorem exists_coproductCommaComparison (ht : IsFinal C t) (x : C _⦋0⦌) :
    let q : ULift.{u} Bool → ((Δ[0] : SSet.{u}) ⟶ C) :=
      fun i => SSet.const (if i.down then t else x)
    let p := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    ∃ e : simplicialUndercategory (Sigma.desc q) ⟶ pullback p (pointedObjectsTarget C),
      e ≫ pullback.fst _ _ ≫ p = simplicialUndercategoryProjection (Sigma.desc q) ∧
        SimplicialMap.IsCategoricalEquivalence e := by
  intro q p
  let T := pointedObjectsTarget C
  let j := finalUndercategoryToPointed ht
  let s := pullback.snd p T
  have he := isCategoricalEquivalence_pullback_fst_of_leftFibration (comma_leftFibration x)
    (isCategoricalEquivalence_finalUndercategoryToPointed ht)
  have sq := (IsPullback.of_hasPullback s j).paste_horiz (IsPullback.of_hasPullback p T)
  rw [show j ≫ T = simplicialUndercategoryProjection (q ⟨true⟩) from
    finalUndercategoryToPointed_target ht] at sq
  obtain ⟨l, r, hpb, hproj⟩ := pair_pullback q
  let i := hpb.isoPullback ≪≫ sq.isoPullback.symm
  have hi := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences i.hom
    (categoricalEquivalences.of_isIso _)
  refine ⟨i.hom ≫ pullback.fst s j, ?_, hi.comp he⟩
  have h : i.hom ≫ (pullback.fst s j ≫ pullback.fst p T) = l := by
    change (hpb.isoPullback.hom ≫ sq.isoPullback.inv) ≫ _ = _
    rw [Category.assoc, sq.isoPullback_inv_fst]
    exact hpb.isoPullback_hom_fst
  simpa only [Category.assoc] using (congrArg (fun a => a ≫ p) h).trans hproj

/-- The forgetful functor admits a left adjoint precisely when each `x` has
a coproduct with `t`. The two copies of the point index the two summands. -/
theorem exists_leftAdjoint_pointedObjectsTarget_iff (ht : IsFinal C t) :
    (∃ F : C ⟶ (pointedObjects C : SSet.{u}),
      IsQuasicategoryLeftAdjoint F (pointedObjectsTarget C)) ↔
      ∀ x : C _⦋0⦌,
        let q : ULift.{u} Bool → ((Δ[0] : SSet.{u}) ⟶ C) :=
          fun i => SSet.const (if i.down then t else x)
        ∃ c, IsInfinityColimit (Sigma.desc q) c := by
  rw [PresentableAdjointFunctor.exists_leftAdjoint_iff_pointUndercategory_initial]
  apply forall_congr'
  intro x
  obtain ⟨e, _, he⟩ := exists_coproductCommaComparison ht x
  let s := pullback.snd (simplicialUndercategoryProjection
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) (pointedObjectsTarget C)
  let : InnerFibration s := ⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _
    ((isLeftFibration_iff_leftFibrations _).mp (comma_leftFibration x))⟩
  let q : ULift.{u} Bool → ((Δ[0] : SSet.{u}) ⟶ C) :=
    fun i => SSet.const (if i.down then t else x)
  have := quasicategory_simplicialUndercategory (Sigma.desc q)
  have := quasicategory_of_innerFibration s
  exact (ZeroToposDisjointCoproducts.hasInitialObject_iff_of_categoricalEquivalences
    he.categoricalEquivalences).symm

/-- Adjoining a disjoint basepoint is left adjoint to forgetting it. -/
theorem exists_leftAdjoint_pointedObjectsTarget (h : ∃ t, IsFinal C t)
    (fin : AdmitsFiniteColimits C) :
    ∃ F : C ⟶ (pointedObjects C : SSet.{u}),
      IsQuasicategoryLeftAdjoint F (pointedObjectsTarget C) := by
  obtain ⟨t, ht⟩ := h
  apply (exists_leftAdjoint_pointedObjectsTarget_iff ht).mpr
  intro x
  exact (admitsFiniteColimits_iff_exists_isInfinityColimit C).mp fin _ _

end HigherAlgebra.PointedObjects
