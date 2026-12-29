module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.SimplicialCategory.NerveMappingSpaceProduct
import HigherAlgebra.SimplicialCategory.NerveMappingSpaces

/-!
# ∞-operads that are nerves of simplicial categories

Let `P` be a simplicial functor from a simplicial category `C` to the category of finite pointed
sets, and let the mapping spaces of `C` be Kan complexes. We give conditions on `P` under which the
map `CoherentNerve.toNerve P` is an ∞-operad (`isInfinityOperad_toNerve`). They are the three
conditions of the definition, stated for the simplices of each degree of the mapping spaces of `C`.
The file `HigherAlgebra.Operad.NerveCriterion` has the analogous criterion for ordinary categories.
-/

public section

open CategoryTheory HigherAlgebra.CoherentNerve HigherAlgebra.Quasicategory HigherToposTheory
open Opposite SSet
open HigherAlgebra.FinitePointed (IsInert ρ)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {C : SmallSimplicialCategory.{u}}
  (P : C ⟶ discreteSimplicialCategory (Cat.of FinitePointed.{u}))

private theorem toNerve_app_eq_iff (x : (simplicialNerveFunctor.obj C) _⦋0⦌)
    (M : FinitePointed.{u}) : (toNerve P).app (op ⦋0⦌) x = ComposableArrows.mk₀ M ↔
      baseObj P (coherentNerveVertexEquiv C x) = M := by
  have h : (toNerve P).app (op ⦋0⦌) x =
      ComposableArrows.mk₀ (baseObj P (coherentNerveVertexEquiv C x)) :=
    ((edgeOver_toNerve_iff P (Edge.id x) _).2 rfl).source
  rw [h]
  exact ⟨fun h ↦ congrArg (fun c : ComposableArrows FinitePointed.{u} 0 ↦ c.obj 0) h,
    congrArg ComposableArrows.mk₀⟩

/-- Let the mapping spaces of `C` be Kan complexes. The map from the nerve of `C` to the nerve of
the category of finite pointed sets given by `P` is an ∞-operad if the following conditions hold.

* Each inert morphism with source under `A` lies under a vertex of a mapping space with source `A`
  that has the universal property of a coCartesian morphism in each degree.
* For each object `B` there are such vertices `m i` over the morphisms `ρ i` such that the mapping
  spaces into `B` decompose in each degree along the `m i`.
* Each family of objects over `⟨1⟩` consists of the targets of such vertices over the morphisms
  `ρ i` with a common source. -/
theorem isInfinityOperad_toNerve (hC : ∀ A B : C, (A ⟶[SSet.{u}] B).KanComplex)
    [(simplicialNerveFunctor.obj C).Quasicategory]
    (hlift : ∀ (A : C) (N : FinitePointed.{u}) (f : baseObj P A ⟶ N), IsInert f →
      ∃ (B : C) (m : (A ⟶[SSet.{u}] B) _⦋0⦌),
        ComposableArrows.mk₁ (baseMap P m) = ComposableArrows.mk₁ f ∧ IsDegreewiseCocartesian P m)
    (hhom : ∀ B : C, ∃ (D : ULift.{u} (Fin (baseObj P B).arity) → C)
      (m : ∀ i, (B ⟶[SSet.{u}] D i) _⦋0⦌),
        (∀ i, ComposableArrows.mk₁ (baseMap P (m i)) = ComposableArrows.mk₁ (ρ (baseObj P B) i) ∧
          IsDegreewiseCocartesian P (m i)) ∧ IsDegreewiseProduct P m)
    (hobj : ∀ (N : FinitePointed.{u}) (D : ULift.{u} (Fin N.arity) → C),
      (∀ i, baseObj P (D i) = FinitePointed.obj 1) →
      ∃ (B : C) (m : ∀ i, (B ⟶[SSet.{u}] D i) _⦋0⦌), baseObj P B = N ∧
        ∀ i, ComposableArrows.mk₁ (baseMap P (m i)) = ComposableArrows.mk₁ (ρ N i) ∧
          IsDegreewiseCocartesian P (m i)) :
    IsInfinityOperad (toNerve P) := by
  have surj := (coherentNerveVertexEquiv C).surjective
  refine isInfinityOperad_iff.2 ⟨fun M N f hf x hx ↦ ?_, fun M N f x y hx hy ↦ ?_,
    fun N z hz ↦ ?_⟩
  · obtain rfl := (toNerve_app_eq_iff P x M).1 hx
    obtain ⟨B, m, hm, h⟩ := hlift _ N f hf
    obtain ⟨y, rfl⟩ := surj B
    obtain ⟨e, rfl⟩ := exists_coherentNerveEdgeEquiv_eq m
    exact ⟨y, e, isCocartesianLift_toNerve hC e hm h⟩
  · obtain rfl := (toNerve_app_eq_iff P x M).1 hx
    obtain rfl := (toNerve_app_eq_iff P y N).1 hy
    obtain ⟨D, m, hm, h⟩ := hhom (coherentNerveVertexEquiv C y)
    choose z hz using fun i ↦ surj (D i)
    obtain rfl := funext hz
    choose e he using fun i ↦ exists_coherentNerveEdgeEquiv_eq (m i)
    obtain rfl := funext he
    have hl (i) := isCocartesianLift_toNerve hC (e i) (hm i).1 (hm i).2
    exact ⟨z, e, hl, isMappingSpaceProduct_toNerve hC (fun i ↦ (hl i).1) h f⟩
  · obtain ⟨B, m, hB, hm⟩ := hobj N _ fun i ↦ (toNerve_app_eq_iff P (z i) _).1 (hz i)
    obtain ⟨y, rfl⟩ := surj B
    choose e he using fun i ↦ exists_coherentNerveEdgeEquiv_eq (m i)
    obtain rfl := funext he
    exact ⟨y, e, (toNerve_app_eq_iff P y N).2 hB,
      fun i ↦ isCocartesianLift_toNerve hC (e i) (hm i).1 (hm i).2⟩

end HigherAlgebra.Operad
