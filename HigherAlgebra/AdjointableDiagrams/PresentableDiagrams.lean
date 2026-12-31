module

public import HigherAlgebra.AdjointableDiagrams.DiagramSubcategories
public import HigherAlgebra.Presentable.PresentableIntersections
import HigherAlgebra.Presentable.CatInfinityPresentable
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.SmallSetLocalityTransfer

/-!
# Presentability of subcategories of diagrams of ∞-categories

`IsPresentableReflective A` says that a subcategory `A` of an ∞-category is presentable and has
small limits, that its inclusion has a left adjoint, and that its inclusion preserves small limits.
We reduce this property for diagrams of an arbitrary small shape to arrows. If the admissible arrows
in `Fun(Δ¹, Cat∞)` form a presentable subcategory whose inclusion is a categorical fibration and has
a left adjoint, then the admissible diagrams of every small shape have the property
(`isPresentableReflective_admissibleDiagrams`).

The admissible diagrams are an intersection of preimages of the admissible arrows under the
restrictions to the edges of the shape. These restrictions are right adjoints, by left Kan
extension.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open HigherAlgebra.Presentable
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

/-- A subcategory `A` of an ∞-category `C` is presentable and has small limits, its inclusion has a
left adjoint, and its inclusion preserves small limits. -/
def IsPresentableReflective {C : SSet.{u + 1}} (A : C.Subcomplex) : Prop :=
  IsPresentableQuasicategory.{u, u + 1} (A : SSet.{u + 1}) ∧
  (∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (p : K ⟶ (A : SSet.{u + 1})),
    ∃ c : simplicialLeftCone K ⟶ (A : SSet.{u + 1}),
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c) ∧
  (∃ L : C ⟶ (A : SSet.{u + 1}), IsQuasicategoryLeftAdjoint L A.ι) ∧
  ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    (c : simplicialLeftCone K ⟶ (A : SSet.{u + 1})), IsLimitDiagram c → IsLimitDiagram (c ≫ A.ι)

/-- It is enough that the subcategory is presentable and that its inclusion has a left adjoint. -/
theorem IsPresentableReflective.of_leftAdjoint {C : SSet.{u + 1}} {A : C.Subcomplex}
    [(A : SSet.{u + 1}).Quasicategory]
    (hA : IsPresentableQuasicategory.{u, u + 1} (A : SSet.{u + 1}))
    (hι : ∃ L : C ⟶ (A : SSet.{u + 1}), IsQuasicategoryLeftAdjoint L A.ι) :
    IsPresentableReflective A :=
  ⟨hA, fun _ _ p ↦ IsPresentableQuasicategory.exists_limitDiagram.{u, u + 1} hA p, hι,
    fun _ _ c hc ↦ hι.choose_spec.isLimitDiagram_comp c hc⟩

variable (E : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop) (Q : SquareCondition.{u})

/-- Suppose that the arrows of small ∞-categories which are admissible for `E` and `Q` form a
presentable subcategory of `Fun(Δ¹, Cat∞)`, and that its inclusion is a categorical fibration and
has a left adjoint. Then the admissible diagrams of every small shape `S` have the same properties
in `Fun(S, Cat∞)`. -/
theorem isPresentableReflective_admissibleDiagrams
    [(admissibleArrows E Q : SSet.{u + 1}).Quasicategory]
    (hA : IsPresentableQuasicategory.{u, u + 1} (admissibleArrows E Q : SSet.{u + 1}))
    (hι : SSet.categoricalFibrations (admissibleArrows E Q).ι)
    (hL : ∃ L, IsQuasicategoryLeftAdjoint L (admissibleArrows E Q).ι)
    (S : SSet.{u + 1}) [FunctorToTypes.Small.{u} S] :
    IsPresentableReflective (admissibleDiagrams E Q S) := by
  have hcat := isPresentableQuasicategory_catInfinity.{u}
  have : Small.{u} ((Δ[1] : SSet.{u + 1}) ⟶ S) := small_of_injective SSet.yonedaEquiv.injective
  obtain ⟨_, h₁, h₂⟩ := isPresentableQuasicategory_and_rightAdjoint_iInf_preimage
    (admissibleArrows E Q) (fun e : (Δ[1] : SSet.{u + 1}) ⟶ S ↦
      (MonoidalClosed.pre e).app catInfinity.{u}) hcat.functorQuasicategory
    hcat.functorQuasicategory hA hι hL fun e ↦
      SmallSetLocality.exists_leftKanExtension_leftAdjoint_of_admitsSmallColimits.{u + 1, u} e
        hcat.2
  rw [admissibleDiagrams_eq_iInf]
  exact .of_leftAdjoint h₁ h₂

end HigherAlgebra.AdjointableDiagrams
