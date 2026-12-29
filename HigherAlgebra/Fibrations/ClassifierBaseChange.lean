module

public import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

/-- A classifier for a pullback fibration takes a vertex to a category equivalent
to the original fiber over its image. The square need not be the chosen pullback. -/
theorem classifierValue_of_isPullback {X Y S T : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ T} {f : Y ⟶ X} {i : T ⟶ S}
    (sq : IsPullback f q p i)
    {χ : SSet.uliftFunctor.{u + 1, u}.obj T ⟶ catInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration q χ) (t : T _⦋0⦌) :
    ∃ F : (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up t))).1 ⟶
        pullback p (SSet.const (i.app (op ⦋0⦌) t) : Δ[0] ⟶ S),
      categoricalEquivalences F := by
  obtain ⟨F, hF⟩ := hχ.exists_fiber_equivalence t
  -- Paste the fiber square at t with the given base change square.
  let v : (Δ[0] : SSet.{u}) ⟶ T := SSet.const t
  have outer := (IsPullback.of_hasPullback q v).paste_horiz sq
  have hv : v ≫ i = (SSet.const (i.app (op ⦋0⦌) t) : Δ[0] ⟶ S) := SSet.const_comp t i
  rw [hv] at outer
  exact ⟨F ≫ outer.isoPullback.hom, categoricalEquivalences.comp_mem _ _
    hF.categoricalEquivalences (categoricalEquivalences.of_isIso _)⟩

end HigherAlgebra.Fibrations
