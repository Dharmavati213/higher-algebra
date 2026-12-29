module

public import HigherAlgebra.Operad.InfinityOperad
public import Mathlib.CategoryTheory.Widesubcategory
import HigherAlgebra.Operad.NerveCriterion

/-!
# Three examples of ∞-operads

We prove that the following maps to the nerve of the category of finite pointed sets are ∞-operads.

* The identity (`isInfinityOperad_id`), which is the commutative ∞-operad.
* The inclusion of the wide subcategory of the morphisms with at most one preimage for each ordinary
  element (`isInfinityOperad_atMostOnePreimage`), which is the ∞-operad `𝔼₀`.
* The inclusion of the wide subcategory of inert morphisms (`isInfinityOperad_inert`), which is the
  trivial ∞-operad.

In each case the functor is faithful and surjective on objects. So the proof reduces to elementary
properties of a class of morphisms: it contains the inert morphisms, it can be cancelled on the left
by inert morphisms, and it is detected by the composites with the morphisms `ρ i` to `⟨1⟩`.
-/

@[expose] public section

open CategoryTheory
open HigherAlgebra.FinitePointed (IsInert ρ comp_ρ_toFun_eq_some_iff)

universe u

namespace HigherAlgebra

namespace FinitePointed

/-- The morphisms of finite pointed sets with at most one preimage for each ordinary element of the
target. -/
def atMostOnePreimage : MorphismProperty FinitePointed.{u} := fun M N f ↦
  ∀ (i : ULift.{u} (Fin N.arity)) (x y : Option (ULift.{u} (Fin M.arity))),
    f.toFun x = some i → f.toFun y = some i → x = y

/-- The class of inert morphisms of finite pointed sets. -/
def inert : MorphismProperty FinitePointed.{u} := fun _ _ f ↦ IsInert f

/-- A morphism belongs to the class `inert` exactly when it is inert. -/
@[simp]
theorem inert_iff {M N : FinitePointed.{u}} (f : M ⟶ N) : inert f ↔ IsInert f :=
  Iff.rfl

/-- An element that is sent to an ordinary element is an ordinary element. -/
private theorem exists_eq_some {M N : FinitePointed.{u}} (f : M ⟶ N)
    {x : Option (ULift.{u} (Fin M.arity))} {i : ULift.{u} (Fin N.arity)}
    (h : f.toFun x = some i) : ∃ j, x = some j := by
  rcases x with _ | j
  · exact absurd (f.map_point.symm.trans h) (Option.some_ne_none i).symm
  · exact ⟨j, rfl⟩

instance : atMostOnePreimage.{u}.IsMultiplicative where
  id_mem _ _ _ _ hx hy := hx.trans hy.symm
  comp_mem f g hf hg i x y hx hy := by
    obtain ⟨j, hj⟩ := exists_eq_some g (x := f.toFun x) hx
    exact hf j x y hj ((hg i _ _ hy hx).trans hj)

instance : inert.{u}.IsMultiplicative where
  id_mem _ i := ⟨some i, rfl, fun _ h ↦ h⟩
  comp_mem f g hf hg i := by
    obtain ⟨y, hy, uy⟩ := hg i
    obtain ⟨j, rfl⟩ := exists_eq_some g hy
    obtain ⟨x, hx, ux⟩ := hf j
    exact ⟨x, (congrArg g.toFun hx).trans hy, fun x' hx' ↦ ux x' (uy _ hx')⟩

end FinitePointed

namespace Operad

open FinitePointed (atMostOnePreimage inert)

/-- The identity of the nerve of the category of finite pointed sets is an ∞-operad. -/
theorem isInfinityOperad_id : IsInfinityOperad (𝟙 FinitePointed.nerve.{u}) :=
  isInfinityOperad_nerveMap_of_faithful (𝟭 FinitePointed.{u}) Function.surjective_id ⊤
    (fun f ↦ ⟨fun _ ↦ ⟨f, rfl⟩, fun _ ↦ trivial⟩) (fun _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    fun _ _ ↦ trivial

private theorem isInfinityOperad_wideSubcategory (W : MorphismProperty FinitePointed.{u})
    [W.IsMultiplicative] (inert : ∀ {M N : FinitePointed.{u}} (f : M ⟶ N), IsInert f → W f)
    (cancel : ∀ {L M N : FinitePointed.{u}} (f : L ⟶ M) (g : M ⟶ N), IsInert f → W (f ≫ g) → W g)
    (detect : ∀ {M N : FinitePointed.{u}} (f : M ⟶ N), (∀ i, W (f ≫ ρ N i)) → W f) :
    IsInfinityOperad (nerveMap.{u, u} (wideSubcategoryInclusion W)) :=
  isInfinityOperad_nerveMap_of_faithful _ (fun M ↦ ⟨⟨M⟩, rfl⟩) W
    (fun f ↦ ⟨fun h ↦ ⟨⟨f, h⟩, rfl⟩, fun ⟨φ, h⟩ ↦ h ▸ φ.property⟩) inert cancel detect

/-- The nerve of the category of finite pointed sets and morphisms with at most one preimage for
each ordinary element is an ∞-operad. -/
theorem isInfinityOperad_atMostOnePreimage :
    IsInfinityOperad (nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})) := by
  refine isInfinityOperad_wideSubcategory _ (fun f h i x y hx hy ↦ (h i).unique hx hy)
    (fun f g hf h i y y' hy hy' ↦ ?_) (fun {M N} f h i x y hx hy ↦ ?_)
  · obtain ⟨j, rfl⟩ := FinitePointed.exists_eq_some g hy
    obtain ⟨j', rfl⟩ := FinitePointed.exists_eq_some g hy'
    obtain ⟨x, hx, -⟩ := hf j
    obtain ⟨x', hx', -⟩ := hf j'
    have : x = x' := h i x x' ((congrArg g.toFun hx).trans hy) ((congrArg g.toFun hx').trans hy')
    exact hx.symm.trans ((congrArg f.toFun this).trans hx')
  · exact h i ⟨0⟩ x y ((comp_ρ_toFun_eq_some_iff f i _ x).2 hx)
      ((comp_ρ_toFun_eq_some_iff f i _ y).2 hy)

/-- The nerve of the category of finite pointed sets and inert morphisms is an ∞-operad. -/
theorem isInfinityOperad_inert :
    IsInfinityOperad (nerveMap.{u, u} (wideSubcategoryInclusion inert.{u})) := by
  refine isInfinityOperad_wideSubcategory _ (fun _ h ↦ h) (fun f g hf h i ↦ ?_) (fun f h i ↦ ?_)
  · obtain ⟨x, hx, ux⟩ := h i
    refine ⟨f.toFun x, hx, fun y hy ↦ ?_⟩
    obtain ⟨j, rfl⟩ := FinitePointed.exists_eq_some g hy
    obtain ⟨x', hx', -⟩ := hf j
    rw [← ux x' ((congrArg g.toFun hx').trans hy)]
    exact hx'.symm
  · obtain ⟨x, hx, ux⟩ := h i ⟨0⟩
    exact ⟨x, (comp_ρ_toFun_eq_some_iff f i _ x).1 hx,
      fun y hy ↦ ux y ((comp_ρ_toFun_eq_some_iff f i _ y).2 hy)⟩

end Operad

end HigherAlgebra
