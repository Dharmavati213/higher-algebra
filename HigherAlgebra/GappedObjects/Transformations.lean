module

public import HigherAlgebra.GappedObjects.BoundaryMaps
public import HigherAlgebra.Quasicategories.TransformationComponents
import HigherAlgebra.Limits.Rectangles
import HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# Transformations of gapped objects and boundary maps

Let `F` and `F'` be functors on the pairs `i ≤ j` in a partially ordered set, with values in a
quasicategory, and let `θ` be a morphism from `F` to `F'` in the homotopy category of functors. The
components of `θ` commute with the morphisms between the values. If `F` is a gapped object, then they
also commute with the boundary maps of `F` and `F'`, because `θ` gives maps between the cofiber
sequences. We also show that restriction along an order-preserving map does not change the boundary
maps.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- A morphism between functors gives a map between the images of a square. Its values at 00 and 11
are components of the morphism. -/
theorem Limits.hasSquareMap_natTransComponent {K C : SSet.{u}} [C.Quasicategory] {f g : K ⟶ C}
    (θ : functorHomotopyObj f ⟶ functorHomotopyObj g) (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K) :
    HasSquareMap (SSet.functionSpaceVertexEquiv _ C (τ ≫ f))
      (SSet.functionSpaceVertexEquiv _ C (τ ≫ g))
      (natTransComponent θ (τ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
      (natTransComponent θ (τ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
  obtain ⟨H, rfl⟩ := exists_natTransHom_eq θ
  have key (a : Fin 2) : Represents (lift (SSet.const (squareShapeVertex a a)) (𝟙 _) ≫
      τ ▷ Δ[1] ≫ H.h) (natTransComponent (natTransHom H)
        (τ.app (op ⦋0⦌) (squareShapeVertex a a))) := by
    rw [natTransComponent_natTransHom]
    refine ⟨_, (homEdge_yoneda H _).trans ?_, rfl⟩
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  refine hasSquareMap_iff_exists_represents.2 ⟨τ ▷ Δ[1] ≫ H.h, ?_, ?_, key 0, key 1⟩
  · rw [SSet.ι₀_comp_assoc]
    exact congrArg (τ ≫ ·) H.h₀
  · rw [SSet.ι₁_comp_assoc]
    exact congrArg (τ ≫ ·) H.h₁

namespace GappedObjects

variable {I J : Type u} [PartialOrder I] [PartialOrder J] {C : SSet.{u}} [C.Quasicategory]
  {F F' : nerve (OrderedPairs I) ⟶ C} (θ : functorHomotopyObj F ⟶ functorHomotopyObj F')

/-- The components of a morphism between functors on pairs commute with the morphisms between the
values. -/
theorem valueHom_comp_natTransComponent {p q : OrderedPairs I} (h : p ≤ q) :
    valueHom F h ≫ natTransComponent θ (nerveEquiv.symm q) =
      natTransComponent θ (nerveEquiv.symm p) ≫ valueHom F' h :=
  natTransComponent_naturality θ (homMk (nerve.edgeMk (homOfLE h)))

variable {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} {i j k : I} {hij : i ≤ j} {hjk : j ≤ k}

/-- The components of a morphism between functors on pairs commute with the boundary maps, if the
source is a gapped object. -/
theorem IsGapped.natTransComponent_comp_eq (hF : IsGapped F) (hσ : IsSuspensionSection σ) {d d'}
    (h : IsBoundary σ F hij hjk d) (h' : IsBoundary σ F' hij hjk d') :
    natTransComponent θ (OrderedPairs.vertex hjk) ≫ d' =
      d ≫ (mapHomotopyCategory (suspension σ)).map
        (natTransComponent θ (OrderedPairs.vertex hij)) :=
  IsBoundaryMap.comp_eq_comp ((isGapped_iff_isCofiberSequence F).1 hF i j k hij hjk)
    (hσ.isSuspensionSquare _).toIsZeroSquare h h'
    (hasSquareMap_natTransComponent θ (OrderedPairs.square hij hjk)) (hσ.hasSquareMap _)

omit [C.Quasicategory] in
/-- The boundary maps of the restriction of `F` along an order-preserving map are boundary maps of
`F`. -/
theorem isBoundary_map_iff (f : J →o I) {i j k : J} (hij : i ≤ j) (hjk : j ≤ k) {d} :
    IsBoundary σ (OrderedPairs.map f ≫ F) hij hjk d ↔
      IsBoundary σ F (f.monotone hij) (f.monotone hjk) d := by
  have e : cornerSquare (OrderedPairs.map f ≫ F) hij hjk =
      cornerSquare F (f.monotone hij) (f.monotone hjk) := by
    rw [cornerSquare_eq, cornerSquare_eq, ← Category.assoc, OrderedPairs.square_map]
  exact iff_of_eq (congrArg (fun A ↦ IsBoundaryMap _ A _ d) e)

end GappedObjects

end HigherAlgebra
