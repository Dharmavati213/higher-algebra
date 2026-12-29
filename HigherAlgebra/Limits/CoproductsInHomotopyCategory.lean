module

public import HigherAlgebra.Limits.ColimitsOfShape
import HigherAlgebra.Limits.EquivalencesOnMaps
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.LocalizationIntersectionTopos
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Preservation of coproducts, tested on the homotopy category

Let `F : X ⟶ Y` be a functor between quasicategories, and suppose that `Y` has coproducts indexed by
a set `J`. If the functor that `F` induces on homotopy categories preserves coproducts indexed by
`J`, then `F` preserves them (`preservesColimitsOfShape_discrete_of_homotopyCategory`).

A coproduct in a quasicategory is also a coproduct in its homotopy category. So the comparison map
from the coproduct in `Y` of the images to the image of a coproduct in `X` is an isomorphism in the
homotopy category of `Y`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

/-- A morphism between coproducts is an isomorphism if it is compatible with isomorphisms of the
summands. -/
private theorem isIso_of_cofan {C : Type*} [Category* C] {J : Type*} {X Y : J → C} {x y : C}
    {i : ∀ a, X a ⟶ x} {j : ∀ a, Y a ⟶ y} (hx : IsColimit (Cofan.mk x i))
    (hy : IsColimit (Cofan.mk y j)) (φ : ∀ a, X a ⟶ Y a) [hφ : ∀ a, IsIso (φ a)] (f : x ⟶ y)
    (hf : ∀ a, i a ≫ f = φ a ≫ j a) : IsIso f := by
  let g : y ⟶ x := Cofan.IsColimit.desc hy fun a ↦ inv (φ a) ≫ i a
  have hg (a) : j a ≫ g = inv (φ a) ≫ i a := Cofan.IsColimit.fac hy _ a
  refine ⟨g, Cofan.IsColimit.hom_ext hx _ _ fun a ↦ ?_, Cofan.IsColimit.hom_ext hy _ _ fun a ↦ ?_⟩
  · change i a ≫ f ≫ g = i a ≫ 𝟙 x
    rw [← Category.assoc, hf, Category.assoc, hg, IsIso.hom_inv_id_assoc, Category.comp_id]
  · change j a ≫ g ≫ f = j a ≫ 𝟙 y
    rw [← Category.assoc, hg, Category.assoc, hf, IsIso.inv_hom_id_assoc, Category.comp_id]

variable {J : Type u} {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]

/-- The edge of a cone from the vertex `k` of its base to the cone point. -/
private noncomputable def leg {K : SSet.{u}} (k : K _⦋0⦌) :
    SSet.Edge ((simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) k)
        (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))) :=
  (colimitConeLeg (𝟙 _) k).ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app
    (Category.comp_id _) (op ⦋0⦌)) _) (congrArg SSet.yonedaEquiv (Category.comp_id _))

/-- A coproduct cone gives a coproduct in the homotopy category. -/
private theorem nonempty_isColimit {q : simplicialJoin (nerve (Discrete J)) (Δ[0] : SSet.{u}) ⟶ Y}
    (hq : IsColimitDiagram q) : Nonempty (IsColimit (Cofan.mk (mk (q.app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialJoinInr _ (Δ[0] : SSet.{u}))))) fun a : J ↦
        (mapHomotopyCategory q).map (homMk (leg (discreteVertex a))))) := by
  have h (a : J) : colimitConeLeg q (discreteVertex a) =
      ((leg (discreteVertex a)).map q).ofEq rfl (SSet.yonedaEquiv_comp _ _).symm := by
    refine SSet.Edge.ext ((colimitConeLeg_edge q _).trans ?_)
    refine Eq.trans ?_ (congrArg (q.app (op ⦋1⦌)) (colimitConeLeg_edge (𝟙 _) _).symm)
    rw [← SSet.yonedaEquiv_comp, Category.comp_id, Category.assoc]
  have h' := IsCoproductDiagram.nonempty_isColimit_cofan (q := q) hq
  simp only [h] at h'
  exact h'

/-- **Preservation of coproducts, tested on the homotopy category.** Let `F : X ⟶ Y` be a functor
between quasicategories, and suppose that `Y` has coproducts indexed by `J`. If the functor between
the homotopy categories preserves coproducts indexed by `J`, then so does `F`. -/
theorem preservesColimitsOfShape_discrete_of_homotopyCategory {F : X ⟶ Y}
    (hY : HasColimitsOfShape (nerve (Discrete J)) Y)
    [CategoryTheory.Limits.PreservesColimitsOfShape (Discrete J) (mapHomotopyCategory F)] :
    PreservesColimitsOfShape (nerve (Discrete J)) F := by
  intro c hc
  let S := simplicialJoin (nerve (Discrete J)) (Δ[0] : SSet.{u})
  have : S.Quasicategory := quasicategory_simplicialJoin _ _
  have := functorSimplicialSet_quasicategory S Y
  have := functorSimplicialSet_quasicategory (nerve (Discrete J)) Y
  obtain ⟨Z, κ, hZ, hκ⟩ := exists_colimit_comparison (𝟙 S) hY
    (SSet.functionSpaceVertexEquiv S Y (c ≫ F))
  obtain ⟨z, rfl⟩ := (SSet.functionSpaceVertexEquiv S Y).surjective Z
  rw [Category.id_comp, Equiv.symm_apply_apply] at hZ
  rw [Category.comp_id] at hκ
  have hφ (k : (nerve (Discrete J)) _⦋0⦌) : IsIso (homMk (functionSpaceEdgeValue κ
      ((simplicialJoinInl (nerve (Discrete J)) (Δ[0] : SSet.{u})).app (op ⦋0⦌) k))) :=
    isIso_homMk_of_edge_eq (κ.map (evalAtVertex _ Y)) _ (functionSpaceEdgeValue_edge κ _).symm
      (hκ k)
  obtain ⟨h₁⟩ := nonempty_isColimit hZ
  obtain ⟨h₂⟩ := nonempty_isColimit hc
  have h₃ := isColimitCofanMkObjOfIsColimit (mapHomotopyCategory F) _ _ h₂
  have : IsIso (homMk κ) :=
    (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff κ).2 fun x ↦ by
      refine isIso_homMk_of_edge_eq _ _ (functionSpaceEdgeValue_edge κ x) ?_
      rcases simplicialJoin_vertex_mem_range _ (Δ[0] : SSet.{u}) x with ⟨k, rfl⟩ | ⟨a, rfl⟩
      · exact hφ k
      · obtain rfl : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = a :=
          SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
        rw [← SSet.yonedaEquiv_comp, Category.id_comp]
        exact isIso_of_cofan (hφ := fun a ↦ hφ _) h₁ h₃ _ _ fun a ↦
          functionSpaceEdgeValue_naturality κ (leg (discreteVertex a))
  exact (isColimitDiagram_iff_of_areHomotopic
    ((areHomotopic_iff_nonempty_iso _ _).2 ⟨@asIso _ _ _ _ (homMk κ) this⟩)).1 hZ

end HigherAlgebra.Limits
