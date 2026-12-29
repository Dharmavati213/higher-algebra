module

public import HigherAlgebra.SimplicialCategory.NerveLowSimplices
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Maps from the nerve of a simplicial category to the nerve of an ordinary category

An ordinary category `E` can be regarded as a simplicial category with constant mapping spaces, and
the nerve of this simplicial category is the nerve of `E`. So a simplicial functor `P` from `C` to
it gives a map `CoherentNerve.toNerve P` from the nerve of `C` to the nerve of `E`. Each simplex `m`
of a mapping space of `C` lies over a morphism `CoherentNerve.baseMap P m` of `E`.

The map `toNerve P` sends the edge of the nerve given by a vertex `m` of a mapping space to the
morphism under `m`. Maps to the nerve of a category are determined by their values on edges, so this
property characterizes `toNerve P`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory Opposite
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- Two maps to the nerve of a category are equal if they agree on edges. -/
theorem nerve_hom_ext_of_edges {E : Type u} [SmallCategory E] {K : SSet.{u}} {f g : K ⟶ nerve E}
    (h : ∀ x : K _⦋1⦌, f.app _ x = g.app _ x) : f = g := by
  refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  induction n using SimplexCategory.rec with | _ m
  obtain _ | m := m
  · have e : x = K.δ 0 (K.σ 0 x) := by
      have := ConcreteCategory.congr_hom (K.δ_comp_σ_self (i := 0)) x
      exact this.symm
    rw [e]
    refine (NatTrans.naturality_apply f (SimplexCategory.δ 0).op _).trans
      (Eq.trans ?_ (NatTrans.naturality_apply g (SimplexCategory.δ 0).op _).symm)
    exact congrArg _ (h _)
  · apply (Nerve.strictSegal E).spineInjective
    refine SSet.Path.ext' fun i ↦ ?_
    refine (NatTrans.naturality_apply f (SimplexCategory.mkOfSucc i).op x).symm.trans
      (Eq.trans ?_ (NatTrans.naturality_apply g (SimplexCategory.mkOfSucc i).op x))
    exact h _

namespace CoherentNerve

variable {C : SmallSimplicialCategory.{u}} {E : Type u} [SmallCategory E]
  (P : C ⟶ discreteSimplicialCategory (Cat.of E))

/-- The object of `E` under an object of `C`. -/
abbrev baseObj (A : C) : E := P.obj A

/-- The morphism of `E` under a simplex of a mapping space of `C`. -/
abbrev baseMap {A B : C} {n : SimplexCategoryᵒᵖ} (m : (A ⟶[SSet.{u}] B).obj n) :
    baseObj P A ⟶ baseObj P B :=
  (P.map A B).app n m

/-- The simplicial operators do not change the morphism under a simplex. -/
theorem baseMap_map {A B : C} {n k : SimplexCategoryᵒᵖ} (s : n ⟶ k)
    (m : (A ⟶[SSet.{u}] B).obj n) : baseMap P ((A ⟶[SSet.{u}] B).map s m) = baseMap P m :=
  (NatTrans.naturality_apply (P.map A B) s m).trans
    (discreteSimplicialHom_restrict (C := Cat.of E) s (baseMap P m))

/-- The map from the nerve of `C` to the nerve of `E` given by a simplicial functor `P`. -/
noncomputable abbrev toNerve : simplicialNerveFunctor.obj C ⟶ nerve E :=
  simplicialNerveFunctor.map P ≫ (discreteSimplicialNerveIso E).inv

/-- The map `toNerve P` sends an edge to the morphism of `E` under it. -/
theorem toNerve_app_one (s : (simplicialNerveFunctor.obj C) _⦋1⦌) :
    (toNerve P).app _ s = ComposableArrows.mk₁ (baseMap P (arrow s 0 1 (by decide))) := by
  let c : ComposableArrows E 1 := ComposableArrows.mk₁ (baseMap P (arrow s 0 1 (by decide)))
  have h : (simplicialNerveFunctor.map P).app _ s =
      (discreteSimplicialNerveIso E).hom.app (op ⦋1⦌) c := by
    rw [discreteSimplicialNerveIso_hom]
    refine ext_one (C := discreteSimplicialCategory (Cat.of E)) (funext fun i ↦ ?_) .rfl
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      clear c s
      decide +revert
    · rfl
    · rfl
  refine (congrArg ((discreteSimplicialNerveIso E).inv.app (op ⦋1⦌)) h).trans ?_
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (discreteSimplicialNerveIso E).hom_inv_id (op ⦋1⦌)) c

/-- The map `toNerve P` is the only map that sends each edge to the morphism of `E` under it. -/
theorem eq_toNerve_iff (q : simplicialNerveFunctor.obj C ⟶ nerve E) :
    q = toNerve P ↔ ∀ s : (simplicialNerveFunctor.obj C) _⦋1⦌,
      q.app _ s = ComposableArrows.mk₁ (baseMap P (arrow s 0 1 (by decide))) := by
  refine ⟨?_, fun h ↦ nerve_hom_ext_of_edges fun s ↦ (h s).trans (toNerve_app_one P s).symm⟩
  rintro rfl
  exact toNerve_app_one P

/-- The map `toNerve P` sends the edge given by a vertex `m` of a mapping space to the morphism
under `m`. -/
theorem toNerve_app_yonedaEquiv {A B : C} (e : CoherentNerveEdge A B) :
    (toNerve P).app _ (SSet.yonedaEquiv e.val) =
      ComposableArrows.mk₁ (baseMap P (coherentNerveEdgeEquiv A B e)) := by
  obtain ⟨f, hx, hy⟩ := e
  obtain rfl := (coherentNerveEdge_source f).symm.trans hx
  obtain rfl := (coherentNerveEdge_target f).symm.trans hy
  refine (toNerve_app_one P _).trans ?_
  refine congrArg (fun m : ((SSet.yonedaEquiv f).obj coherentIntervalSource ⟶[SSet.{u}]
    (SSet.yonedaEquiv f).obj coherentIntervalTarget) _⦋0⦌ ↦
      ComposableArrows.mk₁ (baseMap P m)) ?_
  have h := (coherentNerveEdgeEquiv_apply (C := C) ⟨f, hx, hy⟩).trans
    (congrArg (SSet.unitHomEquiv _)
      (congrArg (coherentIntervalPathIso.hom ≫ ·) (Category.comp_id _)))
  refine Eq.trans ?_ h.symm
  refine Eq.trans ?_ (map_app_eq_arrow (C := C) (SSet.yonedaEquiv f) (i := 0) (j := 1) (by decide)
    (by decide) ((coherentIntervalPathIso.hom).app (op ⦋0⦌) PUnit.unit)).symm
  exact (map_const_zero _ _).symm

end CoherentNerve

end HigherAlgebra
