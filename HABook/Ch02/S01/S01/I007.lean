module

public import HASpec.Ch02.S01.S01.I007
import HigherAlgebra.ColoredOperad.OperatorsFibers

public section

open CategoryTheory

universe u v w

namespace HABook

open HigherAlgebra ColoredOperad

/-- If `ρ` keeps only `i`, the fiber of `ρ` over the ordinary element of `⟨1⟩` has the one element
`i`. -/
private theorem existsUnique_fiber {n : ℕ} (i : ULift.{w} (Fin n))
    (ρ : FinitePointed.obj.{w} n ⟶ FinitePointed.obj 1)
    (hρ : ∀ x, ρ.toFun x = if x = some i then some ⟨0⟩ else none) :
    ∃ h : ∀ j, ρ.toFun (some i) = some j, ∀ j (i' : FinitePointed.Fiber ρ j), i' = ⟨i, h j⟩ := by
  refine ⟨fun j ↦ by rw [hρ, ite_eq_left rfl, FinitePointed.eq_up_zero j], fun j i' ↦ ?_⟩
  by_contra h
  have := i'.2
  rw [hρ, ite_eq_right fun h' ↦ h (Subtype.ext (Option.some.inj h'))] at this
  exact Option.some_ne_none _ this.symm

/-- Higher Algebra, Construction 2.1.1.7. The category of operators of a colored operad, its fibers
over finite pointed sets, and the operations as morphisms. -/
theorem operatorCategory : HASpec.operatorCategory.{u, v, w} := by
  intro O Mul one comp h
  let C : ColoredOperad O Mul := ⟨one, @comp, h.1, h.2.1, h.2.2⟩
  let _ : Category.{v} O := C.category
  let _ : Category.{max v w} (Σ S : FinitePointed.{w}, ULift.{w} (Fin S.arity) → O) :=
    Operators.category (C := C)
  refine ⟨Operators.category (C := C), fun A B ↦ Equiv.refl _, fun A ↦ rfl,
    fun A B D f g ↦ rfl, ⟨Operators.homSingleEquiv (C := C), Operators.homSingleEquiv_one,
      fun A B Y f hf ψ ↦ Operators.homSingleEquiv_comp Y f hf ψ⟩,
    C.category, fun X Y ↦ Equiv.refl _, fun X ↦ rfl,
    fun X Y Z f g ↦ rfl, ?_⟩
  have := Operators.isEquivalence_singleFunctor (C := C)
  refine ⟨(Operators.singleFunctor C).asEquivalence, fun X ↦ rfl, fun X Y f ↦ HEq.rfl, fun n ↦ ?_⟩
  have := Operators.isEquivalence_fiberFunctor (C := C) (FinitePointed.obj n)
  refine ⟨(Operators.fiberFunctor C (FinitePointed.obj n)).asEquivalence, fun X ↦ rfl,
    fun X Y f ↦ HEq.rfl, fun i ↦ ?_⟩
  obtain ⟨hi, hs⟩ := existsUnique_fiber i ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
    fun _ ↦ rfl
  exact ⟨{ app := fun X ↦ Operators.lift (Operators.of C _ X) _ (fun j ↦ ⟨i, hi j⟩) hs
           naturality := fun X Y f ↦ Operators.vertical_comp_lift _ _ hs f },
    fun X ↦ Operators.isStronglyCocartesian_lift (Operators.of C _ X) _ (fun j ↦ ⟨i, hi j⟩) hs⟩

end HABook
