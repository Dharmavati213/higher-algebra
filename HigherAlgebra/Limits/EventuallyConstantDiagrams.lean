module

public import HigherAlgebra.Nerve.SmallNerve
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherAlgebra.Nerve.HomotopyDiagram
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter4.WeaklyContractibleColimits

/-!
# Colimits of eventually constant sequences in a quasicategory

Let `F` be a sequence `F 0 ⟶ F 1 ⟶ F 2 ⟶ ...` in a quasicategory whose maps are equivalences from
some place `N` on. Then `F` has a colimit. The functor `m ↦ N + m` is cofinal, so it is enough to
find a colimit of the shifted sequence. All maps of this sequence are equivalences, and its shape is
weakly contractible because `0` is the least natural number.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherAlgebra.Nerve
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

private abbrev addLeft (N : ℕ) : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun m ↦ N + m) fun _ _ h ↦ Nat.add_le_add_left h N

private theorem isCofinal_addLeft (N : ℕ) : IsCofinal (smallNerveMap.{u} (addLeft N)) := by
  refine (isCofinal_nerveMap_iff _).2 fun d ↦ ?_
  let c : StructuredArrow d (smallFunctor.{u} (addLeft N)) :=
    .mk (Y := AsSmall.up.obj (ULift.down d - N)) (AsSmall.up.map (homOfLE le_add_tsub))
  refine isWeaklyContractible_nerve_of_isInitial (c := c) (IsInitial.ofUniqueHom (fun X ↦
    StructuredArrow.homMk (AsSmall.up.map (homOfLE ?_)) (ULift.ext (Subsingleton.elim _ _)))
      fun _ _ ↦ StructuredArrow.hom_ext _ _ (ULift.ext (Subsingleton.elim _ _)))
  have h : ULift.down d ≤ N + ULift.down X.right := leOfHom X.hom.down
  exact Nat.sub_le_iff_le_add'.2 h

/-- A sequence in a quasicategory whose maps are equivalences from some place on has a colimit. -/
theorem exists_isColimitDiagram_of_isIso_smallHom {C : SSet.{u}} [C.Quasicategory]
    (F : smallNerve.{u} ℕ ⟶ C) (N : ℕ)
    (hF : ∀ (m m' : ℕ) (f : m ⟶ m'), N ≤ m → IsIso (smallHom F f)) :
    ∃ c : simplicialRightCone (smallNerve.{u} ℕ) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ c = F ∧ IsColimitDiagram c := by
  obtain ⟨q, hq, hc⟩ := exists_isColimitDiagram_of_isWeaklyContractible
    (isWeaklyContractible_nerve_of_isInitial (A := AsSmall.{u} ℕ) (c := AsSmall.up.obj 0)
      (IsInitial.ofUniqueHom (fun n ↦ AsSmall.up.map (homOfLE (Nat.zero_le (ULift.down n))))
        fun _ _ ↦ ULift.ext (Subsingleton.elim _ _)))
    (smallNerveMap (addLeft N) ≫ F) fun e ↦ (isIso_homMk_app_iff _ e).2
      ((isIso_smallHom_smallNerveMap_comp_iff _ _ (ComposableArrows.hom e).down).2
        (hF _ _ _ (Nat.le_add_right _ _)))
  exact exists_colimitDiagram_of_cofinal_restriction (isCofinal_addLeft N) F hq hc

end HigherAlgebra.Limits
