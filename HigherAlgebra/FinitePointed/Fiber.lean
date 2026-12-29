module

public import HigherAlgebra.FinitePointed.Defs
public import Mathlib.Logic.Equiv.Basic

/-!
# Fibers of maps of finite pointed sets

For a map `α : S ⟶ T` of finite pointed sets, `Fiber α j` is the set of ordinary elements of `S`
that go to the ordinary element `j` of `T`. This file has the bijections that are needed to index
families of operations by such fibers.

* The fiber of a composite is the disjoint union of fibers of the first map.
* If only the basepoint goes to the basepoint, the fibers cover the source.
* If every fiber of `f` has exactly one element, the fibers of `f ≫ g` are those of `g`.
-/

@[expose] public section

open CategoryTheory

universe w

namespace HigherAlgebra

namespace FinitePointed

variable {S T U : FinitePointed.{w}}

/-- The ordinary elements that go to the ordinary element `j`. -/
abbrev Fiber (α : S ⟶ T) (j : ULift.{w} (Fin T.arity)) : Type w :=
  {i : ULift.{w} (Fin S.arity) // α.toFun (some i) = some j}

/-- The fiber of a composite is the disjoint union of fibers of the first map. -/
noncomputable def sigmaFiberComp (α : S ⟶ T) (β : T ⟶ U) (k : ULift.{w} (Fin U.arity)) :
    (Σ j : Fiber β k, Fiber α j.1) ≃ Fiber (α ≫ β) k :=
  Equiv.ofBijective (fun p ↦ ⟨p.2.1, (congrArg β.toFun p.2.2).trans p.1.2⟩) (by
    constructor
    · rintro ⟨⟨j, hj⟩, i, hi⟩ ⟨⟨j', hj'⟩, i', hi'⟩ h
      obtain rfl : i = i' := congrArg Subtype.val h
      obtain rfl : j = j' := Option.some.inj (hi.symm.trans hi')
      rfl
    · rintro ⟨i, hi⟩
      change β.toFun (α.toFun (some i)) = some k at hi
      cases hj : α.toFun (some i) with
      | none => rw [hj, β.map_point] at hi; cases hi
      | some j => exact ⟨⟨⟨j, hj ▸ hi⟩, i, hj⟩, rfl⟩)

/-! ### Maps that send only the basepoint to the basepoint -/

/-- If only the basepoint goes to the basepoint, ordinary elements go to ordinary elements. -/
theorem exists_toFun_eq_some {α : S ⟶ T} (hα : α.toFun ⁻¹' {none} = {none})
    (i : ULift.{w} (Fin S.arity)) : ∃ j, α.toFun (some i) = some j := by
  cases hj : α.toFun (some i) with
  | none => cases (hα.subset hj : some i = none)
  | some j => exact ⟨j, rfl⟩

/-- If only the basepoint goes to the basepoint, the source is the disjoint union of the fibers. -/
noncomputable def sigmaFiber (α : S ⟶ T) (hα : α.toFun ⁻¹' {none} = {none}) :
    (Σ j, Fiber α j) ≃ ULift.{w} (Fin S.arity) :=
  Equiv.ofBijective (fun p ↦ p.2.1) (by
    constructor
    · rintro ⟨j, i, hi⟩ ⟨j', i', hi'⟩ (rfl : i = i')
      obtain rfl : j = j' := Option.some.inj (hi.symm.trans hi')
      rfl
    · intro i
      obtain ⟨j, hj⟩ := exists_toFun_eq_some hα i
      exact ⟨⟨j, i, hj⟩, rfl⟩)

/-- The identity sends only the basepoint to the basepoint. -/
theorem preimage_none_of_eq_id {α : S ⟶ S} (h : α = 𝟙 S) : α.toFun ⁻¹' {none} = {none} := by
  subst h
  rfl

/-- The maps that send only the basepoint to the basepoint are closed under composition. -/
theorem comp_preimage_none {α : S ⟶ T} {β : T ⟶ U} (hα : α.toFun ⁻¹' {none} = {none})
    (hβ : β.toFun ⁻¹' {none} = {none}) : (α ≫ β).toFun ⁻¹' {none} = {none} := by
  change α.toFun ⁻¹' (β.toFun ⁻¹' {none}) = _
  rw [hβ, hα]

/-- The set `⟨1⟩` has one ordinary element. -/
theorem eq_up_zero (j : ULift.{w} (Fin (obj.{w} 1).arity)) : j = ⟨0⟩ := by
  obtain ⟨j⟩ := j
  exact congrArg ULift.up (Subsingleton.elim (α := Fin 1) j 0)

/-- The map to `⟨1⟩` that sends every ordinary element to the ordinary element. -/
def toOne (S : FinitePointed.{w}) : S ⟶ obj.{w} 1 :=
  ⟨fun x ↦ x.map fun _ ↦ ⟨0⟩, rfl⟩

/-- The map `toOne S` sends only the basepoint to the basepoint. -/
theorem toOne_preimage_none (S : FinitePointed.{w}) : (toOne S).toFun ⁻¹' {none} = {none} := by
  ext x; cases x <;> simp [toOne]

/-- `toOne S` is the only map to `⟨1⟩` that sends only the basepoint to the basepoint. -/
theorem eq_toOne {α : S ⟶ obj.{w} 1} (hα : α.toFun ⁻¹' {none} = {none}) : α = toOne S := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact α.map_point
  | some i =>
    obtain ⟨j, hj⟩ := exists_toFun_eq_some hα i
    rw [hj, eq_up_zero j]
    rfl

/-- If only the basepoint goes to the basepoint, the fiber of a map to `⟨1⟩` is the whole source. -/
def equivFiberOne {α : S ⟶ obj.{w} 1} (hα : α.toFun ⁻¹' {none} = {none})
    (j : ULift.{w} (Fin (obj.{w} 1).arity)) : ULift.{w} (Fin S.arity) ≃ Fiber α j :=
  ⟨fun i ↦ ⟨i, by
      obtain ⟨j', hj⟩ := exists_toFun_eq_some hα i
      rw [hj, eq_up_zero j, eq_up_zero j']⟩,
    Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### Maps whose fibers have one element -/

/-- The fiber of the identity over `j` has the one element `j`. -/
theorem fiber_id_eq (j : ULift.{w} (Fin S.arity)) (i : Fiber (𝟙 S) j) : i = ⟨j, rfl⟩ :=
  Subtype.ext (Option.some.inj i.2)

section UniqueFiber

variable (f : S ⟶ T) (s : ∀ j, Fiber f j) (hs : ∀ j i, i = s j) (g : T ⟶ U)
  (k : ULift.{w} (Fin U.arity))

/-- If every fiber of `f` has exactly one element, the fibers of `f ≫ g` are those of `g`. -/
noncomputable def fiberCompEquiv : Fiber (f ≫ g) k ≃ Fiber g k :=
  (sigmaFiberComp f g k).symm.trans ⟨fun p ↦ p.1, fun j ↦ ⟨j, s j.1⟩,
    fun p ↦ Sigma.ext rfl (heq_of_eq (hs p.1.1 p.2).symm), fun _ ↦ rfl⟩

/-- `fiberCompEquiv` sends an element of the fiber of `f` over `j` to `j`. -/
theorem fiberCompEquiv_sigmaFiberComp (j : Fiber g k) (a : Fiber f j.1) :
    fiberCompEquiv f s hs g k (sigmaFiberComp f g k ⟨j, a⟩) = j := by
  simp [fiberCompEquiv]

/-- An element of a fiber of `f ≫ g` is the element that `s` gives for its image in `T`. -/
theorem eq_fiberCompEquiv (i : Fiber (f ≫ g) k) :
    i.1 = (s (fiberCompEquiv f s hs g k i).1).1 := by
  obtain ⟨⟨j, a⟩, rfl⟩ := (sigmaFiberComp f g k).surjective i
  rw [fiberCompEquiv_sigmaFiberComp]
  exact congrArg Subtype.val (hs j.1 a)

end UniqueFiber

end FinitePointed

end HigherAlgebra
