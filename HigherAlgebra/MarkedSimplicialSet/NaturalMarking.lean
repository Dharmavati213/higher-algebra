module

public import HigherAlgebra.MarkedSimplicialSet.RestrictedMarking
public import HigherToposTheory.Chapter2.CocartesianEdges
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

public section

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- Marking the coCartesian edges over `T` and adding the degenerate edges gives
exactly the coCartesian edges over `T`, provided all marked edges lie over `T`. -/
theorem marked_eq_cocartesian [S.Quasicategory] (X : MarkedOver T)
    [InnerFibration X.obj.hom.hom]
    (h : X.obj.left.marked =
      {e | e ≫ X.obj.hom.hom ∈ T ∧ IsCocartesianEdge X.obj.hom.hom e} ∪ Set.range SSet.const) :
    X.obj.left.marked = {e | e ≫ X.obj.hom.hom ∈ T ∧ IsCocartesianEdge X.obj.hom.hom e} := by
  rw [h]
  apply Set.union_eq_self_of_subset_right
  rintro _ ⟨x, rfl⟩
  exact ⟨X.property _ (X.obj.left.const_mem x),
    (isCocartesianEdge_iff_shared _ _).mpr
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const _ x)⟩

/-- A map underlies a morphism of restricted marked objects exactly when it lies
over the base and preserves the marked edges. -/
theorem map_iff_exists_hom (X Y : MarkedOver T) (F : X.obj.left.obj ⟶ Y.obj.left.obj) :
    (F ≫ Y.obj.hom.hom = X.obj.hom.hom ∧
      ∀ e ∈ X.obj.left.marked, e ≫ F ∈ Y.obj.left.marked) ↔
      ∃ g : X ⟶ Y, g.hom.left.hom = F := by
  constructor
  · rintro ⟨h, hm⟩
    let f : X.obj.left ⟶ Y.obj.left := ⟨F, fun he => hm _ he⟩
    exact ⟨ObjectProperty.homMk (Over.homMk f (MarkedSSet.hom_ext h)), rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨congrArg (fun k => k.hom) (Over.w g.hom), fun _ he => g.hom.left.map_mem he⟩

end HigherAlgebra.MarkedOver
