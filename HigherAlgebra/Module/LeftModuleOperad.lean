module

public import HigherAlgebra.Operad.AssociativeFiberOrders
import HigherAlgebra.Operad.NerveCriterion
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import all HigherAlgebra.Operad.Associative

/-!
# The ∞-operad of left modules

The left module operad has two colors, `a` for the algebra and `m` for the module. We describe its
category of operators `LeftModuleOperators`. An object is a natural number `n` with a set `S` of
elements of `⟨n⟩`, the elements of color `m`. A morphism to `(n', S')` is a map of finite pointed
sets with orderings of its fibers. It sends an element of `S` to `S'` or to the basepoint, and each
fiber over an element of `S'` contains exactly one element of `S`, which is the last element of this
fiber.

The nerve of the projection to finite pointed sets is an ∞-operad
(`isInfinityOperad_leftModule`). The objects with `S = ∅` form the associative operad
(`LeftModuleOperators.ofAssociative`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory SSet
open scoped Simplicial

universe u

namespace HigherAlgebra

open FinitePointed (IsFiberwiseOrder IsInert OrdinaryFiber ρ isInert_ρ comp_ρ_toFun_eq_some_iff)

/-- The objects of the category of operators of the left module operad: a natural number `n` with
the set of the elements of color `m` in `⟨n⟩`. -/
def LeftModuleOperators : Type u :=
  Σ n : FiberOrderedOperators.{u}, Set (ULift.{u} (Fin n.down))

namespace LeftModuleOperators

open FiberOrderedOperators (toFinitePointed toAssociativeOperators)

variable {X Y Z : LeftModuleOperators.{u}}

/-- The condition on a map of finite pointed sets with ordered fibers to be an operation of the left
module operad. -/
def IsOperation (X Y : LeftModuleOperators.{u}) (f : X.1 ⟶ Y.1) : Prop :=
  (∀ i ∈ X.2, ∀ j, f.1.toFun (some i) = some j → j ∈ Y.2) ∧
  ∀ j ∈ Y.2, (∃! i : OrdinaryFiber f.1 j, i.1 ∈ X.2) ∧
    ∀ i : OrdinaryFiber f.1 j, i.1 ∈ X.2 → ∀ x : OrdinaryFiber f.1 j, (f.2 j).1 x i

/-- The same condition in terms of the union of the orderings of the fibers. -/
def IsOperationRel {M N : FinitePointed.{u}} (S : Set (ULift.{u} (Fin M.arity)))
    (T : Set (ULift.{u} (Fin N.arity))) (α : M ⟶ N)
    (le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop) : Prop :=
  (∀ i ∈ S, ∀ j, α.toFun (some i) = some j → j ∈ T) ∧
  ∀ j ∈ T, ∃ i ∈ S, α.toFun (some i) = some j ∧
    (∀ i' ∈ S, α.toFun (some i') = some j → i' = i) ∧ ∀ x, α.toFun (some x) = some j → le x i

theorem isOperation_iff (f : X.1 ⟶ Y.1) :
    IsOperation X Y f ↔ IsOperationRel (M := toFinitePointed X.1) (N := toFinitePointed Y.1)
      X.2 Y.2 f.1 (FiberOrderedOperators.Hom.rel f) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨i, hi, hu⟩, h⟩
    exact ⟨i.1, hi, i.2, fun i' hi' h' ↦ congrArg Subtype.val (hu ⟨i', h'⟩ hi'), fun x hx ↦
      (FiberOrderedOperators.Hom.rel_iff f hx i.2).2 (h i hi ⟨x, hx⟩)⟩
  · rintro ⟨i, hi, hij, hu, h⟩
    refine ⟨⟨⟨i, hij⟩, hi, fun i' hi' ↦ Subtype.ext (hu _ hi' i'.2)⟩, fun i' hi' x ↦ ?_⟩
    obtain rfl : i' = ⟨i, hij⟩ := Subtype.ext (hu _ hi' i'.2)
    exact (FiberOrderedOperators.Hom.rel_iff f x.2 hij).1 (h _ x.2)

theorem IsOperationRel.comp {A B C : AssociativeOperators.{u}} {S : Set (ULift.{u} (Fin A.1.arity))}
    {T : Set (ULift.{u} (Fin B.1.arity))} {U : Set (ULift.{u} (Fin C.1.arity))} {f : A ⟶ B}
    {g : B ⟶ C} (hf : IsOperationRel S T f.1.1 f.1.2) (hg : IsOperationRel T U g.1.1 g.1.2) :
    IsOperationRel S U (f ≫ g).1.1 (f ≫ g).1.2 := by
  have lift (a k) (h : g.1.1.toFun (f.1.1.toFun (some a)) = some k) :
      ∃ i, f.1.1.toFun (some a) = some i ∧ g.1.1.toFun (some i) = some k := by
    obtain ⟨i, hi⟩ := FinitePointed.exists_eq_some g.1.1 h
    exact ⟨i, hi, hi ▸ h⟩
  refine ⟨fun i hi k h ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨j, hj, hk⟩ := lift i k h
    exact hg.1 j (hf.1 i hi j hj) k hk
  · obtain ⟨j, hj, hjk, hju, hjm⟩ := hg.2 k hk
    obtain ⟨i, hi, hij, hiu, him⟩ := hf.2 j hj
    refine ⟨i, hi, (congrArg g.1.1.toFun hij).trans hjk, fun i' hi' h ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨j', hj', hk'⟩ := lift i' k h
      obtain rfl := hju j' (hf.1 i' hi' j' hj') hk'
      exact hiu i' hi' hj'
    · obtain ⟨y, hy, hyk⟩ := lift x k hx
      refine ⟨y, j, hy, hij, hjm y hyk, ?_⟩
      rintro rfl
      exact him x hy

theorem isOperation_id (X : LeftModuleOperators.{u}) : IsOperation X X (𝟙 X.1) :=
  ⟨fun _ hi _ hj ↦ Option.some.inj hj ▸ hi, fun j hj ↦
    ⟨⟨⟨j, rfl⟩, hj, fun x _ ↦ Subtype.ext (Option.some.inj x.2)⟩, fun _ _ _ ↦ trivial⟩⟩

theorem IsOperation.comp {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} (hf : IsOperation X Y f)
    (hg : IsOperation Y Z g) : IsOperation X Z (f ≫ g) := by
  rw [isOperation_iff] at hf hg ⊢
  have h := IsOperationRel.comp (f := toAssociativeOperators.map f)
    (g := toAssociativeOperators.map g) hf hg
  rw [← Functor.map_comp] at h
  exact h

/-- The category of operators of the left module operad. -/
instance : SmallCategory LeftModuleOperators.{u} where
  Hom X Y := { f : X.1 ⟶ Y.1 // IsOperation X Y f }
  id X := ⟨𝟙 X.1, isOperation_id X⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The functor to the associative operad that forgets the colors. -/
def toFiberOrderedOperators : LeftModuleOperators.{u} ⥤ FiberOrderedOperators.{u} where
  obj X := X.1
  map f := f.1

/-- The functor from the associative operad to the left module operad. All colors are `a`. -/
def ofAssociative : FiberOrderedOperators.{u} ⥤ LeftModuleOperators.{u} where
  obj n := ⟨n, ∅⟩
  map f := ⟨f, ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩⟩

/-- The projection to finite pointed sets. -/
abbrev projection : LeftModuleOperators.{u} ⥤ FinitePointed.{u} :=
  toFiberOrderedOperators ⋙ FiberOrderedOperators.projection

/-- The object `m`, the color of the module. -/
abbrev moduleColor : LeftModuleOperators.{u} := ⟨⟨1⟩, Set.univ⟩

end LeftModuleOperators

end HigherAlgebra
