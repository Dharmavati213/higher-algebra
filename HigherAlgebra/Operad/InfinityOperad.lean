module

public import HigherAlgebra.FinitePointed.Defs
public import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherAlgebra.Quasicategory.CocartesianTransport
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# ∞-operads

Let `p : X ⟶ N(Fin∗)` be a map from a quasicategory to the nerve of the category of finite pointed
sets. A morphism of finite pointed sets is inert when each ordinary element of the target has
exactly one preimage. For an ordinary element `i` of `N`, the inert morphism `ρ N i : N ⟶ ⟨1⟩` sends
`i` to the ordinary element and all other elements to the basepoint.

The predicate `IsInfinityOperad p` is the conjunction of three conditions.

* `HasInertLifts p`: inert morphisms have coCartesian lifts with given source.
* `HasSegalMappingSpaces p`: for an object `y` over `N` and coCartesian edges `e i : y ⟶ z i` over
  the morphisms `ρ N i`, the part of the mapping space from `x` to `y` over a morphism `f` is
  equivalent to the product of the parts of the mapping spaces from `x` to `z i` over `f ≫ ρ N i`.
* `HasSegalObjects p`: objects `z i` over `⟨1⟩` are the targets of coCartesian edges over the
  morphisms `ρ N i` with a common source over `N`.

The second condition is stated for all coCartesian edges over the morphisms `ρ N i`. Two choices
differ by invertible edges over an identity, so it holds for all choices if it holds for one. This
gives the criterion `isInfinityOperad_iff`.
The first condition gives a map between the fibers of `p` for each inert morphism
(`HasInertLifts.exists_fiber_transport`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace FinitePointed

/-- A morphism of finite pointed sets is inert if each ordinary element of the target has exactly
one preimage. -/
def IsInert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i

/-- The morphism to `⟨1⟩` that sends `i` to the ordinary element and all other elements to the
basepoint. -/
def ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
  ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩

/-- The value of `ρ N i` at an element. -/
theorem ρ_toFun (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity))
    (x : Option (ULift.{u} (Fin N.arity))) :
    (ρ N i).toFun x = if x = some i then some ⟨0⟩ else none :=
  rfl

/-- The composite of `f` with `ρ N i` sends an element to an ordinary element exactly when `f` sends
it to `i`. -/
theorem comp_ρ_toFun_eq_some_iff {M N : FinitePointed.{u}} (f : M ⟶ N)
    (i : ULift.{u} (Fin N.arity)) (j : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity))
    (x : Option (ULift.{u} (Fin M.arity))) :
    (f ≫ ρ N i).toFun x = some j ↔ f.toFun x = some i := by
  obtain rfl : j = ⟨0⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  change (if f.toFun x = some i then some _ else none) = some _ ↔ _
  split_ifs with h <;> simp [h]

/-- The morphisms `ρ N i` are inert. -/
theorem isInert_ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : IsInert (ρ N i) :=
  fun j ↦ ⟨some i, (comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).2 rfl,
    fun x hx ↦ (comp_ρ_toFun_eq_some_iff (𝟙 N) i j x).1 hx⟩

end FinitePointed

namespace Operad

open FinitePointed (IsInert ρ)

variable {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})

/-! ### The conditions -/

/-- Every inert morphism has a coCartesian lift with given source. -/
def HasInertLifts : Prop :=
  ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), IsInert f → ∀ x : X _⦋0⦌,
    p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
    ∃ (y : X _⦋0⦌) (e : Edge x y), IsCocartesianLift p e f

/-- Mapping spaces into an object `y` over `N` are products of mapping spaces into the targets of
coCartesian lifts of the morphisms `ρ N i` with source `y`. -/
def HasSegalMappingSpaces [X.Quasicategory] : Prop :=
  ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
    p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M → p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N →
    ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
      (∀ i, IsCocartesianLift p (e i) (ρ N i)) → IsMappingSpaceProduct p (ρ N) f x y z e

/-- Every family of objects over `⟨1⟩` consists of the targets of coCartesian lifts of the morphisms
`ρ N i` with a common source over `N`. -/
def HasSegalObjects : Prop :=
  ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
    (∀ i, p.app (op ⦋0⦌) (z i) = ComposableArrows.mk₀ (FinitePointed.obj 1)) →
    ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)), p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N ∧
      ∀ i, IsCocartesianLift p (e i) (ρ N i)

/-- A map from a quasicategory to the nerve of the category of finite pointed sets is an ∞-operad
if inert morphisms have coCartesian lifts, and objects and mapping spaces over `N` decompose along
the morphisms `ρ N i`. -/
def IsInfinityOperad [X.Quasicategory] : Prop :=
  HasInertLifts p ∧ HasSegalMappingSpaces p ∧ HasSegalObjects p

variable {p}

/-! ### Independence of the choice of lifts -/

/-- In the definition of an ∞-operad it is enough to check the condition on mapping spaces for one
choice of coCartesian lifts of the morphisms `ρ N i`. -/
theorem isInfinityOperad_iff [X.Quasicategory] :
    IsInfinityOperad p ↔ HasInertLifts p ∧
      (∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
        p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M → p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N →
        ∃ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
          (∀ i, IsCocartesianLift p (e i) (ρ N i)) ∧ IsMappingSpaceProduct p (ρ N) f x y z e) ∧
      HasSegalObjects p := by
  refine and_congr_right fun h₁ ↦ and_congr_left fun _ ↦
    ⟨fun h₂ M N f x y hx hy ↦ ?_, fun h₂ M N f x y hx hy z e he ↦ ?_⟩
  · choose z e he using fun i ↦ h₁ N _ (ρ N i) (FinitePointed.isInert_ρ N i) y hy
    exact ⟨z, e, he, h₂ M N f x y hx hy z e he⟩
  · obtain ⟨z', e', he', h⟩ := h₂ M N f x y hx hy
    exact h.of_isCocartesianLift he' he

/-! ### Fibers -/

/-- Coherent transport between the fibers of `p` along an inert morphism `f`: a map `F` of fibers
and a homotopy over `f` from the inclusion of the first fiber to its composite with `F`. The
homotopy is a coCartesian edge at each object. -/
theorem HasInertLifts.exists_fiber_transport [X.Quasicategory] (h : HasInertLifts p)
    {M N : FinitePointed.{u}} (f : M ⟶ N) (hf : IsInert f) :
    ∃ (F : pullback p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ _) ⟶
        pullback p (SSet.const (ComposableArrows.mk₀ N) : (Δ[0] : SSet.{u}) ⟶ _))
      (H : pullback p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ _) ⊗ Δ[1] ⟶ X),
      ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
      ∀ c, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  refine Quasicategory.exists_fiber_transport (p := p) (nerve.edgeMk f) fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  obtain ⟨y, e, he, hc⟩ := h M N f hf x (SSet.yonedaEquiv.symm.injective (by
    rw [← SSet.yonedaEquiv_symm_comp, hx]
    exact (nerve.edgeMk f).δ_one_yonedaEquiv_symm))
  refine ⟨SSet.yonedaEquiv.symm e.edge, e.δ_one_yonedaEquiv_symm, ?_, hc⟩
  rw [SSet.yonedaEquiv_symm_comp]
  exact congrArg _ he

end Operad

end HigherAlgebra
