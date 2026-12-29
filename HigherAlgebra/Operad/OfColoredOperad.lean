module

public import HigherAlgebra.ColoredOperad.Operators
public import HigherAlgebra.Operad.InfinityOperad
import HigherAlgebra.ColoredOperad.OperatorsFibers
import HigherAlgebra.ColoredOperad.OperatorsProducts
import HigherAlgebra.FinitePointed.InertFiberCard
import HigherAlgebra.Operad.NerveCriterion

/-!
# The ∞-operad of a colored operad

Let `C` be a colored operad. The nerve of its category of operators, with the projection to the
nerve of the category of finite pointed sets, is an ∞-operad
(`ColoredOperad.isInfinityOperad_nerveMap_projection`).

We verify the conditions of `isInfinityOperad_nerveMap` for the functor `C.projection`.

* For an inert map `f`, the fiber over each element other than the base point has exactly one
  element. So `Operators.lift` gives a strongly coCartesian lift of `f` whose components are units
  up to relabelling.
* Let `X` be a family of colors indexed by the ordinary elements of `N`. The lift of `ρ N i` with
  source `X` is the morphism `Operators.toSingle X i` to the color `X i`. A morphism to `X` over `f`
  is the same as a family of morphisms to the colors `X i` over the morphisms `f ≫ ρ N i`
  (`Operators.existsUnique_comp_toSingle_eq`).
* An object over `⟨1⟩` is one color. So a family of such objects is a family `X` of colors, and it
  consists of the targets of the morphisms `Operators.toSingle X i`.
-/

public section

open CategoryTheory
open CategoryTheory.Functor (IsStronglyCocartesian)

universe u v w

namespace HigherAlgebra

open FinitePointed (ρ fiberρ_eq)

namespace ColoredOperad

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v}
  {C : ColoredOperad O Mul}

namespace Operators

private theorem isHomLift_projection_iff {A B : C.Operators} {f : A.1 ⟶ B.1} (φ : Hom A B) :
    C.projection.IsHomLift f (a := A) (b := B) φ ↔ φ.1 = f := by
  constructor
  · intro h
    exact (@IsHomLift.eq_of_isHomLift _ _ _ _ C.projection A B f φ h).symm
  · rintro rfl
    exact Functor.IsHomLift.map (p := C.projection) (a := A) (b := B) φ

variable {N : FinitePointed.{w}} (X : ULift.{w} (Fin N.arity) → O)

private theorem isStronglyCocartesian_toSingle (i : ULift.{w} (Fin N.arity)) :
    IsStronglyCocartesian C.projection (ρ N i) (a := of C N X) (b := single C (X i))
      (toSingle X i) :=
  isStronglyCocartesian_lift (of C N X) (ρ N i) _ (fiberρ_eq i)

end Operators

/-- The nerve of the category of operators of a colored operad is an ∞-operad. -/
theorem isInfinityOperad_nerveMap_projection {O : Type u}
    {Mul : ∀ (I : Type (max u v w)) [Finite I], (I → O) → O → Type v} (C : ColoredOperad O Mul) :
    Operad.IsInfinityOperad (nerveMap.{max u v w, max u v w} C.projection) := by
  refine Operad.isInfinityOperad_nerveMap.{max u v w} C.projection
    (fun A N f hf ↦ ?_) (fun ⟨N, X⟩ ↦ ?_) (fun N z hz ↦ ?_)
  · choose s hs using fun j ↦
      Nat.card_eq_one_iff_exists.1 ((FinitePointed.isInert_iff_card_fiber f).1 hf j)
    exact ⟨_, _, Operators.isStronglyCocartesian_lift A f s hs⟩
  · refine ⟨fun i ↦ Operators.single C (X i), fun i ↦ Operators.toSingle X i,
      Operators.isStronglyCocartesian_toSingle X, fun A f g hg ↦ ?_⟩
    obtain ⟨h, ⟨h₁, h₂⟩, h₃⟩ := Operators.existsUnique_comp_toSingle_eq (A := A) (X := X) f g
      fun i ↦ (Operators.isHomLift_projection_iff _).1 (hg i)
    exact ⟨h, ⟨(Operators.isHomLift_projection_iff _).2 h₁, h₂⟩,
      fun h' ⟨h₄, h₅⟩ ↦ h₃ h' ⟨(Operators.isHomLift_projection_iff _).1 h₄, h₅⟩⟩
  · choose X hX using fun i ↦ Operators.exists_eq_single (hz i)
    obtain rfl : (fun i ↦ Operators.single C (X i)) = z := funext hX
    exact ⟨Operators.of C N X, fun i ↦ Operators.toSingle X i, rfl,
      Operators.isStronglyCocartesian_toSingle X⟩

end ColoredOperad

end HigherAlgebra
