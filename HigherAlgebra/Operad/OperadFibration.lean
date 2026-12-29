module

public import HigherAlgebra.Operad.OperadMap
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

/-!
# Fibrations of ∞-operads

A map of ∞-operads is a fibration of ∞-operads if it is a categorical fibration. For maps to a
quasicategory this means that the map is an inner fibration and that equivalences lift
(`isOperadFibration_iff_exists_edge`). The structure map `p : X ⟶ N(Fin∗)` of an ∞-operad is a
fibration of ∞-operads to the commutative ∞-operad, which is the identity of `N(Fin∗)`. Fibrations
of ∞-operads are closed under composition.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Opposite SSet
open HigherToposTheory (IsEquivalenceEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y Z : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}
  {r : Z ⟶ FinitePointed.nerve.{u}} {F : X ⟶ Y} {G : Y ⟶ Z}

variable (p q F) in
/-- A map of ∞-operads is a fibration of ∞-operads if it is a categorical fibration. -/
def IsOperadFibration : Prop :=
  IsOperadMap p q F ∧ IsCategoricalFibration F

/-- A map of ∞-operads is a fibration of ∞-operads if and only if it is an inner fibration and every
equivalence `F(x) ⟶ y` is the image of an equivalence with source `x`. -/
theorem isOperadFibration_iff_exists_edge [Y.Quasicategory] (hF : IsOperadMap p q F) :
    IsOperadFibration p q F ↔ InnerFibration F ∧
      ∀ (x : X _⦋0⦌) (y : Y _⦋0⦌) (e : Edge (F.app (op ⦋0⦌) x) y),
        IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) →
        ∃ (x' : X _⦋0⦌) (l : Edge x x'), IsEquivalenceEdge (SSet.yonedaEquiv.symm l.edge) ∧
          F.app (op ⦋1⦌) l.edge = e.edge :=
  (and_iff_right hF).trans (Quasicategory.isCategoricalFibration_iff_exists_edge F)

/-- Fibrations of ∞-operads are closed under composition. -/
theorem IsOperadFibration.comp (hF : IsOperadFibration p q F) (hG : IsOperadFibration q r G) :
    IsOperadFibration p r (F ≫ G) := by
  refine ⟨hF.1.comp hG.1, fun i _ hi ↦ ?_⟩
  have := hF.2 i hi
  have := hG.2 i hi
  infer_instance

/-- Every map `p` to the nerve of the category of finite pointed sets is a map of ∞-operads from `p`
to the identity of the nerve. -/
theorem isOperadMap_structureMap (p : X ⟶ FinitePointed.nerve.{u}) :
    IsOperadMap p (𝟙 FinitePointed.nerve.{u}) p := by
  refine ⟨Category.comp_id p, fun e he ↦ ⟨by rw [Category.comp_id]; exact he.1, ?_⟩⟩
  exact (HigherToposTheory.IsCocartesianFibration.left_eq_univ_of_isIso
    (p := 𝟙 FinitePointed.nerve.{u})).ge (Set.mem_univ _)

/-- A map to the nerve of the category of finite pointed sets with coCartesian lifts of inert
morphisms is a fibration of ∞-operads to the identity of the nerve. The other two conditions on
∞-operads are not needed. -/
theorem HasInertLifts.isOperadFibration [X.Quasicategory] (hp : HasInertLifts p) :
    IsOperadFibration p (𝟙 FinitePointed.nerve.{u}) p :=
  ⟨isOperadMap_structureMap p,
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).2
      hp.categoricalFibrations⟩

/-- The structure map of an ∞-operad is a fibration of ∞-operads to the commutative ∞-operad. -/
theorem IsInfinityOperad.isOperadFibration [X.Quasicategory] (hp : IsInfinityOperad p) :
    IsOperadFibration p (𝟙 FinitePointed.nerve.{u}) p :=
  hp.1.isOperadFibration

end HigherAlgebra.Operad
