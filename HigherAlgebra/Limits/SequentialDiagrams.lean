module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherToposTheory.Chapter4.Cofinality
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Limits.HasLimits
import HigherAlgebra.Limits.ColimitPreservation
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.SequentialDiagramComparison
import HigherToposTheory.Chapter5.WellOrderedDiagrams
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors

/-!
# Sequential colimits

A sequence in a quasicategory is a diagram on the nerve of the natural numbers (`sequenceShape`).

* A quasicategory has colimits of sequences exactly when it has colimits of diagrams on the nerve of
  the integers (`hasColimitsOfShape_sequenceShape_iff_int`). The inclusion of the natural numbers in
  the integers is cofinal and has a retraction.
* Let `A` be an ordinary category. The nerve of `A` has colimits of shape `nerve J` exactly when `A`
  has colimits of shape `J` (`hasColimitsOfShape_nerve_iff`). In particular the nerve of `A` has
  colimits of sequences exactly when `A` has colimits of functors on the natural numbers.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Limits

/-- The shape of sequences, the nerve of the natural numbers. -/
abbrev sequenceShape : SSet.{u} := nerve (ULift.{u} ℕ)

/-! ### Diagrams on the integers -/

/-- The inclusion of the natural numbers in the integers, as a map of nerves. -/
@[expose] def natToInt : sequenceShape.{u} ⟶ nerve (ULift.{u} ℤ) :=
  nerveMap (Monotone.functor (f := fun n : ULift.{u} ℕ ↦ (⟨(n.down : ℤ)⟩ : ULift.{u} ℤ))
    fun _ _ h ↦ Int.ofNat_le.2 h)

/-- The inclusion of the natural numbers in the integers is cofinal. -/
theorem isCofinal_natToInt : IsCofinal natToInt.{u} :=
  isCofinal_nerveMap_of_isDirected
    (f := fun n : ULift.{u} ℕ ↦ (⟨(n.down : ℤ)⟩ : ULift.{u} ℤ)) (fun _ _ h ↦ Int.ofNat_le.2 h)
    fun b ↦ ⟨⟨b.down.toNat⟩, Int.self_le_toNat _⟩

/-- A quasicategory has colimits of sequences exactly when it has colimits of diagrams on the nerve
of the integers. -/
theorem hasColimitsOfShape_sequenceShape_iff_int {C : SSet.{u}} [C.Quasicategory] :
    HasColimitsOfShape sequenceShape C ↔ HasColimitsOfShape (nerve (ULift.{u} ℤ)) C := by
  refine ⟨.of_isCofinal isCofinal_natToInt, fun h p ↦ ?_⟩
  let r : nerve (ULift.{u} ℤ) ⟶ sequenceShape.{u} :=
    nerveMap (Monotone.functor (f := fun n : ULift.{u} ℤ ↦ (⟨n.down.toNat⟩ : ULift.{u} ℕ))
      fun _ _ h ↦ Int.toNat_le_toNat h)
  have hr : natToInt ≫ r = 𝟙 _ :=
    nerve_hom_ext_of_vertices fun _ ↦ congrArg ULift.up (Int.toNat_natCast _)
  obtain ⟨q, h₁, h₂⟩ := h (r ≫ p)
  refine ⟨simplicialRightConeFunctor.map natToInt ≫ q, ?_,
    (isCofinal_natToInt.isColimitDiagram_reindex_iff q).2 h₂⟩
  calc simplicialJoinInl _ _ ≫ simplicialRightConeFunctor.map natToInt ≫ q
      = (natToInt ≫ simplicialJoinInl _ Δ[0]) ≫ q :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) (simplicialJoinInl_naturality _ _))
    _ = (natToInt ≫ r) ≫ p :=
        (Category.assoc _ _ _).trans
          ((congrArg (natToInt ≫ ·) h₁).trans (Category.assoc _ _ _).symm)
    _ = p := (congrArg (· ≫ p) hr).trans (Category.id_comp p)

/-! ### Nerves of ordinary categories -/

section Nerve

variable {J A : Type u} [SmallCategory J] [SmallCategory A]

/-- Every cone in the nerve of a category is given by a cocone. -/
private theorem exists_nerveCoconeDiagram_eq (F : J ⥤ A)
    (c : simplicialJoin (nerve J) (Δ[0] : SSet.{u}) ⟶ nerve A)
    (hc : simplicialJoinInl _ _ ≫ c = nerveMap F) :
    ∃ s : Limits.Cocone F, nerveCoconeDiagram s = c := by
  let x := (simplicialUndercategoryVertexEquiv (nerveMap F)).symm ⟨c, hc⟩
  let s : Limits.Cocone F := nerveEquiv ((nerveCoconeIso F).inv.app (op ⦋0⦌) x)
  refine ⟨s, ?_⟩
  have hx : (nerveCoconeIso F).hom.app (op ⦋0⦌) (nerveEquiv.symm s) = x :=
    (congrArg _ (nerveEquiv.symm_apply_apply _)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (nerveCoconeIso F).inv_hom_id _) x)
  rw [nerveCoconeDiagram_eq_vertexEquiv]
  exact (congrArg (fun y ↦ (simplicialUndercategoryVertexEquiv (nerveMap F) y).val) hx).trans
    (congrArg Subtype.val (Equiv.apply_symm_apply _ _))

private theorem hasColimitsOfShape_nerve_iff_of_small :
    HasColimitsOfShape (nerve J) (nerve A) ↔ CategoryTheory.Limits.HasColimitsOfShape J A := by
  refine ⟨fun h ↦ ⟨fun F ↦ ?_⟩, fun h p ↦ ?_⟩
  · obtain ⟨c, hc, hcol⟩ := h (nerveMap F)
    obtain ⟨s, rfl⟩ := exists_nerveCoconeDiagram_eq F c hc
    exact ⟨⟨s, ((isColimitDiagram_nerveCoconeDiagram_iff s).1 hcol).some⟩⟩
  · exact ⟨nerveCoconeDiagram (Limits.colimit.cocone (nerveFunctorPreimage p)),
      (nerveCoconeDiagram_inl _).trans (nerveMap_nerveFunctorPreimage p),
      (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨Limits.colimit.isColimit _⟩⟩

end Nerve

/-- The nerve of a category and the nerve of its copy with morphisms in a larger universe. -/
private def nerveAsSmallIso (A : Type w) [Category.{v} A] : nerve A ≅ nerve (AsSmall.{0} A) where
  hom := { app _ := ↾fun x ↦ (x ⋙ AsSmall.up : ComposableArrows _ _) }
  inv := { app _ := ↾fun x ↦ (x ⋙ AsSmall.down : ComposableArrows _ _) }

/-- The nerve of a category `A` has colimits of shape `nerve J` exactly when `A` has colimits of
shape `J`. -/
theorem hasColimitsOfShape_nerve_iff {J : Type (max w v)} [SmallCategory J] (A : Type w)
    [Category.{v} A] :
    HasColimitsOfShape (nerve J) (nerve A) ↔ CategoryTheory.Limits.HasColimitsOfShape J A := by
  have h₁ : HasColimitsOfShape (nerve J) (nerve A) ↔
      HasColimitsOfShape (nerve J) (nerve (AsSmall.{0} A)) :=
    ⟨.of_iso (nerveAsSmallIso A), .of_iso (nerveAsSmallIso A).symm⟩
  rw [h₁, hasColimitsOfShape_nerve_iff_of_small]
  exact ⟨fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence (AsSmall.equiv (C := A)).functor,
    fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence (AsSmall.equiv (C := A)).inverse⟩

/-- The nerve of a category `A` has colimits of sequences exactly when `A` has colimits of functors
on the natural numbers. -/
theorem hasColimitsOfShape_sequenceShape_nerve_iff (A : Type w) [Category.{v} A] :
    HasColimitsOfShape sequenceShape (nerve A) ↔ CategoryTheory.Limits.HasColimitsOfShape ℕ A := by
  let e : ULift.{max w v} ℕ ≌ ℕ := ULift.orderIso.equivalence
  rw [hasColimitsOfShape_nerve_iff]
  exact ⟨fun _ ↦ Limits.hasColimitsOfShape_of_equivalence e,
    fun _ ↦ Limits.hasColimitsOfShape_of_equivalence e.symm⟩

end HigherAlgebra.Limits
