module

public import HigherAlgebra.ColoredOperad.Basic
public import HigherAlgebra.FinitePointed.Fiber
public import Mathlib.CategoryTheory.Functor.Basic

/-!
# The category of operators of a colored operad

An object of the category of operators of a colored operad `C` is a finite pointed set `S` with a
color for each ordinary element. A morphism over a map `α` of finite pointed sets has an
operation for each ordinary element `j` of the target. The inputs of this operation are the colors
at the elements of the fiber of `α` over `j`. Forgetting the colors and operations gives the functor
`ColoredOperad.projection` to finite pointed sets.

The fiber of a composite is the disjoint union of fibers of the first map. So the composition of `C`
gives the composition of morphisms, and associativity of `C` gives associativity. A morphism over an
identity has components indexed by one-element fibers. The unit laws therefore follow from the
rules for relabelling.

The operations of `C` can be read off from this category. The operations with inputs `A` and output
`Y` are the morphisms from `A` to the one-element family `Y` over the map that sends only the
basepoint to the basepoint. This is `Operators.homSingleEquiv`.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace HigherAlgebra

namespace ColoredOperad

open FinitePointed

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v}

/-- The objects of the category of operators. These are finite families of colors, indexed by the
ordinary elements of a finite pointed set. -/
@[nolint unusedArguments]
def Operators (_ : ColoredOperad O Mul) : Type (max u w) :=
  Σ S : FinitePointed.{w}, ULift.{w} (Fin S.arity) → O

variable (C : ColoredOperad O Mul)

namespace Operators

variable {C}

variable (C) in
/-- The family `X` of colors as an object of the category of operators. -/
abbrev of (S : FinitePointed.{w}) (X : ULift.{w} (Fin S.arity) → O) : C.Operators := ⟨S, X⟩

variable (C) in
/-- The family with one color. -/
abbrev single (X : O) : C.Operators := of C (FinitePointed.obj 1) fun _ ↦ X

/-- A morphism of the category of operators is a map of finite pointed sets with an operation for
each ordinary element of the target. -/
abbrev Hom (A B : C.Operators) : Type (max v w) :=
  Σ α : A.1 ⟶ B.1, ∀ j, Mul (Fiber α j) (fun i ↦ A.2 i.1) (B.2 j)

/-- The bijection from a fiber of an identity to the standard one-element type. -/
abbrev fiberIdEquiv {S : FinitePointed.{w}} (j : ULift.{w} (Fin S.arity)) :
    Fiber (𝟙 S) j ≃ PUnit.{w + 1} :=
  (pointEquiv ⟨j, rfl⟩ (fiber_id_eq j)).symm

variable (C) in
/-- A family of operations with one input, as a morphism over an identity. -/
def vertical {S : FinitePointed.{w}} {X Y : ULift.{w} (Fin S.arity) → O}
    (φ : ∀ j, Mul PUnit (fun _ ↦ X j) (Y j)) : Hom (of C S X) (of C S Y) :=
  ⟨𝟙 S, fun j ↦ C.relabel (fiberIdEquiv j)
    (fun i ↦ congrArg X (congrArg Subtype.val (fiber_id_eq j i))) (φ j)⟩

/-- The identity morphism. Its components are units. -/
def id (A : C.Operators) : Hom A A :=
  vertical C (S := A.1) (X := A.2) (Y := A.2) fun j ↦ C.one (A.2 j)

/-- Composition of morphisms. It uses the composition of the operad along the maps of fibers. -/
noncomputable def comp {A B D : C.Operators} (f : Hom A B) (g : Hom B D) : Hom A D :=
  ⟨f.1 ≫ g.1, fun k ↦ C.comp (sigmaFiberComp f.1 g.1 k) (fun _ _ ↦ rfl) (fun j ↦ f.2 j.1) (g.2 k)⟩

private theorem hom_id_comp {A B : C.Operators} (f : Hom A B) : comp (id A) f = f := by
  obtain ⟨α, φ⟩ := f
  refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ ?_))
  exact (C.comp_relabel_one (sigmaFiberComp (𝟙 A.1) α k) (Equiv.refl (Fiber α k))
    (fun j a ↦ Subtype.ext (Option.some.inj a.2)) (fun j ↦ fiberIdEquiv j.1) (fun _ _ ↦ rfl)
    (fun j a ↦ congrArg A.2 (congrArg Subtype.val (fiber_id_eq j.1 a)))
    (fun _ ↦ rfl) (φ k)).trans (C.relabel_eq_self _ (fun _ ↦ rfl) _ _)

private theorem hom_comp_id {A B : C.Operators} (f : Hom A B) : comp f (id B) = f := by
  obtain ⟨α, φ⟩ := f
  refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ ?_))
  let e : (Σ _ : PUnit.{w + 1}, Fiber α k) ≃ Fiber α k := Equiv.uniqueSigma fun _ ↦ Fiber α k
  refine (C.comp_eq_of_forall_eq (X := fun i ↦ A.2 i.1) (Y := fun j : Fiber (𝟙 B.1) k ↦ B.2 j.1)
    (sigmaFiberComp α (𝟙 B.1) k) ⟨k, rfl⟩ (fiber_id_eq k) e
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun j ↦ φ j.1) _).trans ?_
  refine (congrArg (C.comp (X := fun i : Fiber α k ↦ A.2 i.1) (Y := fun _ ↦ B.2 k) e
    (fun _ _ ↦ rfl) fun _ ↦ φ k)
    (C.relabel_relabel_cancel (pointEquiv ⟨k, rfl⟩ (fiber_id_eq k)) (fiberIdEquiv k)
      (fun _ ↦ rfl) _ (fun j ↦ congrArg B.2 (congrArg Subtype.val (fiber_id_eq k j)))
      (C.one (B.2 k)))).trans ?_
  exact C.comp_one (φ k)

private theorem hom_assoc {A B D E : C.Operators} (f : Hom A B) (g : Hom B D) (h : Hom D E) :
    comp (comp f g) h = comp f (comp g h) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun l ↦ ?_))
  exact C.assoc (sigmaFiberComp f.1 (g.1 ≫ h.1) l) (sigmaFiberComp g.1 h.1 l)
    (sigmaFiberComp (f.1 ≫ g.1) h.1 l) (fun k ↦ sigmaFiberComp f.1 g.1 k.1) (fun _ _ _ ↦ rfl)
    (W := fun i ↦ A.2 i.1) (X := fun j ↦ B.2 j.1) (Y := fun k ↦ D.2 k.1) (fun j ↦ f.2 j.1)
    (fun k ↦ g.2 k.1) (h.2 l)

/-- The category of operators of a colored operad. -/
noncomputable instance category : Category.{max v w} C.Operators where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by exact hom_id_comp
  comp_id := by exact hom_comp_id
  assoc := by exact hom_assoc

end Operators

/-- The functor from the category of operators to finite pointed sets. -/
@[simps]
noncomputable def projection : C.Operators ⥤ FinitePointed.{w} where
  obj A := A.1
  map f := f.1

namespace Operators

variable {C}

/-! ### Operations as morphisms to a single color -/

/-- The operations with inputs `A` and output `Y` are the morphisms to the one-element family `Y`
over the map that sends only the basepoint to the basepoint. -/
noncomputable def homSingleEquiv (A : C.Operators) (Y : O) : Mul (ULift.{w} (Fin A.1.arity)) A.2 Y ≃
    {f : A ⟶ single C Y // (C.projection.map f).toFun ⁻¹' {none} = {none}} where
  toFun m := ⟨(⟨toOne A.1, fun j ↦ C.relabel (equivFiberOne (toOne_preimage_none _) j).symm
    (fun _ ↦ rfl) m⟩ : Hom A (single C Y)), toOne_preimage_none _⟩
  invFun f := C.relabel (equivFiberOne f.2 ⟨0⟩) (fun _ ↦ rfl) (f.1.2 ⟨0⟩)
  left_inv m := by
    let e := equivFiberOne (toOne_preimage_none A.1) ⟨0⟩
    change C.relabel (X := A.2) (X' := fun i : Fiber (toOne A.1) ⟨0⟩ ↦ A.2 i.1) (Y := Y) e
      (fun _ ↦ rfl) (C.relabel e.symm (fun _ ↦ rfl) m) = m
    exact C.relabel_relabel_cancel e e.symm (fun _ ↦ rfl) _ _ m
  right_inv f := by
    obtain ⟨⟨α, φ⟩, hα⟩ := f
    obtain rfl := eq_toOne hα
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_)))
    obtain rfl := eq_up_zero j
    exact C.relabel_relabel_cancel (equivFiberOne (toOne_preimage_none _) ⟨0⟩).symm
      (equivFiberOne hα ⟨0⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (φ ⟨0⟩)

/-- `homSingleEquiv` takes the unit, relabelled to the index type of `⟨1⟩`, to the identity. -/
theorem homSingleEquiv_one (Y : O) : (homSingleEquiv (single C Y) Y
    (C.relabel (X := fun _ ↦ Y) (Equiv.ofUnique (ULift.{w} (Fin 1)) PUnit) (fun _ ↦ rfl)
      (C.one Y))).1 = 𝟙 (single C Y) := by
  let e := equivFiberOne (preimage_none_of_eq_id (S := FinitePointed.obj.{w} 1) rfl) ⟨0⟩
  have : C.relabel (X := fun _ ↦ Y) (Equiv.ofUnique (ULift.{w} (Fin 1)) PUnit) (fun _ ↦ rfl)
      (C.one Y) = (homSingleEquiv (single C Y) Y).symm ⟨𝟙 (single C Y), rfl⟩ := by
    change _ = C.relabel e (fun _ ↦ rfl)
      (C.relabel (fiberIdEquiv ⟨0⟩) (fun _ ↦ rfl) (C.one Y))
    exact (C.relabel_relabel e (fiberIdEquiv ⟨0⟩) (Equiv.ofUnique _ _)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (C.one Y)).symm
  rw [this, Equiv.apply_symm_apply]

/-- `homSingleEquiv` takes the composition of the operad to composition of morphisms. -/
theorem homSingleEquiv_comp {A B : C.Operators} (Y : O) (f : Hom A B)
    (hf : f.1.toFun ⁻¹' {none} = {none}) (ψ : Mul (ULift.{w} (Fin B.1.arity)) B.2 Y) :
    (homSingleEquiv A Y (C.comp (sigmaFiber f.1 hf) (fun _ _ ↦ rfl) f.2 ψ)).1 =
      (f : A ⟶ B) ≫ (homSingleEquiv B Y ψ).1 := by
  have h : (f.1 ≫ toOne B.1).toFun ⁻¹' {none} = {none} :=
    comp_preimage_none hf (toOne_preimage_none B.1)
  have : C.comp (sigmaFiber f.1 hf) (fun _ _ ↦ rfl) f.2 ψ =
      (homSingleEquiv A Y).symm ⟨(f : A ⟶ B) ≫ (homSingleEquiv B Y ψ).1, h⟩ := by
    let e : (Σ j : Fiber (toOne B.1) ⟨0⟩, Fiber f.1 j.1) ≃ ULift.{w} (Fin A.1.arity) :=
      (sigmaFiberComp f.1 (toOne B.1) ⟨0⟩).trans (equivFiberOne h ⟨0⟩).symm
    refine Eq.symm ((C.relabel_comp (equivFiberOne h ⟨0⟩) (sigmaFiberComp f.1 (toOne B.1) ⟨0⟩) e
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _ _).trans ?_)
    exact C.comp_relabel_right (equivFiberOne (toOne_preimage_none B.1) ⟨0⟩).symm e
      (sigmaFiber f.1 hf) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) f.2 ψ
  rw [this, Equiv.apply_symm_apply]

end Operators

end ColoredOperad

end HigherAlgebra
