module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.FilteredUniverse
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsColimitDiagram IsEquivalenceEdge IsLimitDiagram
  IsQuasicategoryLeftAdjoint catInfinity catInfinityEdgeFunctor catInfinityEdgeSource
  catInfinityEdgeTarget simplicialJoinBifunctor simplicialJoinStdIso simplicialLeftCone
  simplicialLeftConeDiagram simplicialRightCone simplicialRightConeDiagram)
open LeanFormalizations.Quasicategories (uliftStdIso)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HASpec

/-- Higher Algebra, Proposition 4.7.5.1 (p. 703). Let `J` be a small ∞-category and let
`q : J ⟶ Cat_∞` be a diagram having a limit `C ∈ Cat_∞`. Let `0 ∈ J` be an object and let
`C^0 = q(0)`. Suppose that:
(1) The evaluation functor `G : C ⟶ C^0` admits a left adjoint `F`.
(2) For every object `j ∈ J`, there exists a morphism `0 ⟶ j` in `J`.

Then `G : C ⟶ C^0` satisfies the hypotheses of the ∞-categorical Barr–Beck theorem
(Theorem 4.7.3.5(c)):
- `G` is conservative (`α` is an equivalence in `C` iff `G(α)` is an equivalence in `C^0`), and
- every `G`-split simplicial object of `C` (Definition 4.7.2.2) admits a colimit in `C`, and
  that colimit is preserved by `G`. -/
def limitDiagramMonadic : Prop :=
  let PreservesBot : MorphismProperty SimplexCategory := fun _ _ f ↦ f.toOrderHom 0 = 0
  letI : PreservesBot.IsMultiplicative :=
    { id_mem := fun _ ↦ rfl
      comp_mem := fun f g hf hg ↦ by
        change g.toOrderHom (f.toOrderHom 0) = 0
        rw [hf, hg] }
  let ΔNegInf := WideSubcategory PreservesBot
  let shiftHom {m n : SimplexCategory} (f : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
    SimplexCategory.Hom.mk
      { toFun := Fin.cases 0 (fun i ↦ (f.toOrderHom i).succ)
        monotone' := fun a b hab ↦ by
          cases a using Fin.cases with
          | zero => exact Fin.zero_le _
          | succ i =>
            cases b using Fin.cases with
            | zero => exact absurd (Nat.le_zero.1 hab) (Nat.succ_ne_zero _)
            | succ j =>
              exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hab)) }
  let inclDeltaToNegInf : SimplexCategory ⥤ ΔNegInf :=
    { obj := fun m ↦ ⟨⦋m.len + 1⦌⟩
      map := fun f ↦ ⟨shiftHom f, rfl⟩
      map_id := fun m ↦ by
        ext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      map_comp := fun f g ↦ by
        ext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl }
  let NDeltaOp : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)
  let NNegInfOp : SSet.{u} := nerve (AsSmall.{u} ΔNegInfᵒᵖ)
  let inclNegInfOp : NDeltaOp ⟶ NNegInfOp :=
    nerveMap (AsSmall.down ⋙ inclDeltaToNegInf.op ⋙ AsSmall.up)
  let isSplit {D : SSet.{u}} (U : NDeltaOp ⟶ D) : Prop :=
    ∃ U' : NNegInfOp ⟶ D, inclNegInfOp ≫ U' = U
  ∀ (J : SSet.{u}) [J.Quasicategory]
    (q : (SSet.uliftFunctor.{u + 1, u}).obj J ⟶ catInfinity.{u})
    (qbar : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj J) ⟶ catInfinity.{u}),
    simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj J) ≫ qbar = q →
    IsLimitDiagram qbar →
    ∀ (v0 : J _⦋0⦌),
      let v0Lift : (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj J :=
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map (SSet.const v0)
      let coneEdge : (Δ[1] : SSet.{u + 1}) ⟶
          simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj J) :=
        (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ v0Lift)
      let GEdge : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} := coneEdge ≫ qbar
      let C : SSet.{u} := (catInfinityEdgeSource GEdge).1
      let C0 : SSet.{u} := (catInfinityEdgeTarget GEdge).1
      let G : C ⟶ C0 := catInfinityEdgeFunctor GEdge
      (∃ F : C0 ⟶ C, IsQuasicategoryLeftAdjoint F G) →
      (∀ j : J _⦋0⦌, Nonempty (Edge v0 j)) →
      (∀ e : (Δ[1] : SSet.{u}) ⟶ C, IsEquivalenceEdge e ↔ IsEquivalenceEdge (e ≫ G)) ∧
      (∀ V : NDeltaOp ⟶ C, isSplit (V ≫ G) →
        (∃ Vbar : simplicialRightCone NDeltaOp ⟶ C,
          simplicialRightConeDiagram.app NDeltaOp ≫ Vbar = V ∧ IsColimitDiagram Vbar) ∧
        (∀ Vbar : simplicialRightCone NDeltaOp ⟶ C,
          simplicialRightConeDiagram.app NDeltaOp ≫ Vbar = V →
          IsColimitDiagram Vbar → IsColimitDiagram (Vbar ≫ G)))

end HASpec
