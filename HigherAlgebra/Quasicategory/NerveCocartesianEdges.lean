module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter3.CartesianMappingSimplexApproximation
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# CoCartesian edges of nerves

Let `F : E ⥤ C` be a functor of ordinary categories. A strongly coCartesian morphism of `E`, in the
sense of Mathlib's `Functor.IsStronglyCocartesian`, is a coCartesian edge of the nerve of `E` over
the nerve of `C`. The proof passes to opposite categories, where it is the known statement on
Cartesian edges.
-/

public section

open CategoryTheory HigherToposTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {E C : Type u} [SmallCategory E] [SmallCategory C] (F : E ⥤ C)

/-- The opposite of a strongly coCartesian morphism is strongly Cartesian. -/
theorem isStronglyCartesian_op {a b : E} (φ : a ⟶ b) [F.IsStronglyCocartesian (F.map φ) φ] :
    F.op.IsStronglyCartesian (F.op.map φ.op) φ.op where
  universal_property' {a'} g φ' _ := by
    have h : g ≫ F.op.map φ.op = F.op.map φ' := IsHomLift.eq_of_isHomLift F.op _ φ'
    have h' : F.map φ ≫ g.unop = F.map φ'.unop := congrArg Quiver.Hom.unop h
    have : F.IsHomLift (F.map φ ≫ g.unop) φ'.unop := h' ▸ inferInstance
    obtain ⟨χ, ⟨hχ, w⟩, hu⟩ := Functor.IsStronglyCocartesian.universal_property' (p := F)
      (f := F.map φ) (φ := φ) g.unop φ'.unop
    have hg : g = F.op.map χ.op :=
      congrArg Quiver.Hom.op (IsHomLift.eq_of_isHomLift F g.unop χ)
    refine ⟨χ.op, ⟨hg ▸ inferInstance, congrArg Quiver.Hom.op w⟩, fun ψ ⟨hψ, w'⟩ ↦ ?_⟩
    have hg' : g.unop = F.map ψ.unop :=
      congrArg Quiver.Hom.unop (IsHomLift.eq_of_isHomLift F.op g ψ)
    exact congrArg Quiver.Hom.op (hu ψ.unop ⟨hg' ▸ inferInstance, congrArg Quiver.Hom.unop w'⟩)

/-- A strongly coCartesian morphism of `E` is a coCartesian edge of the nerve of `E`. -/
theorem isCocartesianEdge_nerveMap {a b : E} (φ : a ⟶ b) [F.IsStronglyCocartesian (F.map φ) φ] :
    IsCocartesianEdge (nerveMap F) (yonedaEquiv.symm (ComposableArrows.mk₁ φ)) := by
  have sq : IsPullback (nerveOpIso E).inv (opFunctor.map (nerveMap F)) (nerveMap F.op)
      (nerveOpIso C).inv := IsPullback.of_horiz_isIso ⟨by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← nerveMap_op_comp_nerveOpIso_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]⟩
  have h := (isCartesianEdge_nerveMap_iff_isStronglyCartesian F.op φ.op).2
    (isStronglyCartesian_op F φ)
  change IsCartesianEdge (opFunctor.map (nerveMap F))
    (LeanFormalizations.Quasicategories.opEdgeMap _)
  refine isCartesianEdge_of_isPullback sq _ ?_
  convert h using 1
  have hop (f : (nerve E) _⦋1⦌) : LeanFormalizations.Quasicategories.opEdgeMap
      (SSet.yonedaEquiv.symm f) = SSet.yonedaEquiv.symm (opObjEquiv.symm f) := by
    simpa [MarkedSSet.unopEdge] using
      opEdgeMap_unopEdge (SSet.yonedaEquiv.symm (opObjEquiv.symm f : (nerve E).op _⦋1⦌))
  refine (congrArg (· ≫ (nerveOpIso E).inv) (hop _)).trans
    ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ ?_))
  exact (nerveOpIso_inv_app E (ComposableArrows.mk₁ φ)).trans
    (ComposableArrows.ext₁ rfl rfl (by change φ.op = 𝟙 _ ≫ φ.op ≫ 𝟙 _; simp))

end HigherAlgebra.Quasicategory
