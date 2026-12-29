module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.FactorizationSystems.Nerve
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.UniqueLifting
import HigherAlgebra.Operad.Examples
import Mathlib.Data.Fintype.EquivFin

/-!
# The inert and active factorization system of an ∞-operad

Let `p : X ⟶ N(Fin∗)` be a map from a quasicategory to the nerve of the category of finite pointed
sets, and suppose that inert morphisms have coCartesian lifts with given source. This holds for
every ∞-operad. We prove that the following two classes of edges form a factorization system on `X`
(`HasInertLifts.isFactorizationSystem`).

* The left class consists of the coCartesian edges over inert morphisms.
* The right class consists of all edges over active morphisms. A morphism of finite pointed sets is
  active if it sends only the basepoint to the basepoint.

In the category of finite pointed sets, every morphism is an inert morphism followed by an active
morphism, and squares from inert to active morphisms have unique diagonals. So the statement is a
case of `FactorizationSystems.isFactorizationSystem_over_nerve`.
-/

public section

open CategoryTheory SSet
open HigherToposTheory (IsCocartesianEdge IsFactorizationSystem nerveEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert)

/-- The class of active morphisms of finite pointed sets. -/
private def active : MorphismProperty FinitePointed.{u} := fun _ _ f ↦ f.toFun ⁻¹' {none} = {none}

private instance : active.{u}.IsMultiplicative where
  id_mem M := FinitePointed.active_iso M M (Iso.refl M)
  comp_mem f g := FinitePointed.active_comp _ _ _ f g

private instance : active.{u}.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦
    FinitePointed.active_iso _ _ (asIso f)

/-- An isomorphism of finite pointed sets is inert. -/
private theorem inert_iso {M N : FinitePointed.{u}} (e : M ≅ N) : IsInert e.hom := fun i ↦
  ⟨e.inv.toFun (some i), congrArg (fun k : N ⟶ N ↦ k.toFun (some i)) e.inv_hom_id, fun x hx ↦
    (congrArg (fun k : M ⟶ M ↦ k.toFun x) e.hom_inv_id).symm.trans (congrArg e.inv.toFun hx)⟩

private instance : FinitePointed.inert.{u}.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦
    inert_iso (asIso f)

/-- Every morphism `f` is an inert morphism followed by an active morphism. The ordinary elements of
the object in the middle are those that `f` does not send to the basepoint. -/
private theorem exists_inert_active_factorization {M N : FinitePointed.{u}} (f : M ⟶ N) :
    ∃ (K : FinitePointed.{u}) (i : M ⟶ K) (a : K ⟶ N), IsInert i ∧ active a ∧ i ≫ a = f := by
  classical
  let S := {x : ULift.{u} (Fin M.arity) // f.toFun (some x) ≠ none}
  let σ : S ≃ ULift.{u} (Fin (Fintype.card S)) := (Fintype.equivFin S).trans Equiv.ulift.symm
  let i : M ⟶ .obj (Fintype.card S) :=
    ⟨fun x ↦ x.bind fun x ↦ if h : f.toFun (some x) ≠ none then some (σ ⟨x, h⟩) else none, rfl⟩
  let a : .obj (Fintype.card S) ⟶ N :=
    ⟨fun y ↦ y.elim none fun y ↦ f.toFun (some (σ.symm y).1), rfl⟩
  have hi (x) : i.toFun (some x) =
    if h : f.toFun (some x) ≠ none then some (σ ⟨x, h⟩) else none := rfl
  refine ⟨_, i, a, fun k ↦ ⟨some (σ.symm k).1, ?_, ?_⟩, ?_, Pointed.Hom.ext (funext ?_)⟩
  · exact (hi _).trans ((dite_eq_left (σ.symm k).2).trans (congrArg some (σ.apply_symm_apply k)))
  · rintro (_ | x) hx
    · exact absurd (i.map_point.symm.trans hx) (Option.some_ne_none k).symm
    · replace hx := (hi x).symm.trans hx
      split_ifs at hx with h
      rw [← Option.some.inj hx, σ.symm_apply_apply]
  · ext (_ | k)
    · exact iff_of_true rfl rfl
    · exact iff_of_false (σ.symm k).2 (Option.some_ne_none k)
  · rintro (_ | x)
    · exact f.map_point.symm
    · change a.toFun (i.toFun (some x)) = _
      rw [hi]
      split_ifs with h
      · exact congrArg (fun s : S ↦ f.toFun (some s.1)) (σ.symm_apply_apply ⟨x, h⟩)
      · exact (not_not.1 h).symm

private instance : FinitePointed.inert.{u}.HasFactorization active where
  nonempty_mapFactorizationData f :=
    have ⟨K, i, a, hi, ha, h⟩ := exists_inert_active_factorization f
    ⟨⟨K, i, a, h, hi, ha⟩⟩

/-- If inert morphisms have coCartesian lifts along `p : X ⟶ N(Fin∗)`, then the coCartesian edges
over inert morphisms and the edges over active morphisms form a factorization system on `X`. -/
theorem HasInertLifts.isFactorizationSystem {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (h : HasInertLifts p) :
    IsFactorizationSystem
      {e | (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ IsInert f) ∧
        IsCocartesianEdge p e}
      {e | ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        e ≫ p = nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}} :=
  FactorizationSystems.isFactorizationSystem_over_nerve (L := FinitePointed.inert) (R := active)
    FinitePointed.hasUniqueLiftingProperty_of_inert_active p h

end HigherAlgebra.Operad
