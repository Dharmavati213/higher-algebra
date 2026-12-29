module

public import HigherAlgebra.DGCategory.Nerve.DegreeZeroInclusion
import HigherAlgebra.DGCategory.Nerve.DerivedHeart
import HigherAlgebra.Nerve.HomotopyCategoryFunctors
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction

/-!
# Projective objects in the nerve of complexes

Let `A` be an abelian category, and let `M` be the nerve of the complexes of projective objects of
`A` that vanish in low degrees. We consider the inclusion of the projective objects in `M`, as
complexes that are concentrated in degree zero.

If `A` has enough projective objects, then this inclusion is fully faithful. Its values are in the
heart, which is equivalent to the nerve of `A` by homology in degree zero, and homology in degree
zero recovers the projective object.

The inclusion also preserves finite coproducts in the homotopy category. The homotopy category of
`M` is a full subcategory of the homotopy category of complexes, and there the inclusion in degree
zero is an additive functor.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory HigherAlgebra.Homology
open HigherAlgebra.Quasicategories
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}
  {j : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶ M.toSSet}

/-- The inclusion of the projective objects in degree zero is fully faithful. -/
theorem IsDegreeZeroInclusion.isFullyFaithful [EnoughProjectives A]
    (hj : M.IsDegreeZeroInclusion j) : SimplicialMap.IsFullyFaithful j := by
  let E := (boundedBelow (isProjective A).FullSubcategory).ι ⋙
    (isProjective A).ι.mapHomologicalComplex (.down ℤ) ⋙ HomologicalComplex.homologyFunctor _ _ 0
  obtain ⟨G, -, hG⟩ := M.exists_homologyFunctor 0
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_hom_nerve G
  have hjΨ : j ≫ Ψ = nerveMap (degreeZeroComplex A ⋙ E) := by
    refine (existsUnique_hom_nerve (mapHomotopyCategory j ⋙ G)).unique
      (fun s ↦ (hΨ (j.app _ s)).trans (congrArg (ComposableArrows.arrowEquiv.symm <|
        G.mapArrow.obj ·) (SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
          (Edge.mk' (j.app _ s)).toTruncated ((Edge.mk' s).map j).toTruncated rfl))) fun s ↦ ?_
    rw [hj.mapHomotopyCategory_comp_eq (E := E) hG]
    refine Eq.trans ?_ (congrArg (fun f ↦ ComposableArrows.mk₁ ((degreeZeroComplex A ⋙ E).map f))
      (nerveHomotopyCategoryFunctor_map _ (Edge.mk' s)).symm)
    exact (congrArg ((nerveMap (degreeZeroComplex A ⋙ E)).app _)
      ((nerve.mk₁_homEquiv_apply (Edge.mk' s)).trans (ComposableArrows.mk₁_hom s)).symm).trans
        (nerveMap_app_mk₁ _ _)
  let j' : CategoryTheory.nerve _ ⟶ (M.heart : SSet) := SSet.Subcomplex.lift j
    (range_le_fullSubcategory_of_vertices _ j fun x ↦ hj.mem_heart (.mk x))
  have hj' : j' ≫ M.heart.ι = j := SSet.Subcomplex.lift_ι _ _
  have hι : SimplicialMap.IsFullyFaithful (M.heart.ι ≫ Ψ) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences_heart fun t ↦ (hΨ t.1).trans
          (congrArg ComposableArrows.arrowEquiv.symm (hG _ _ (Edge.mk' t.1)))))).1
  have hj'' : SimplicialMap.IsFullyFaithful (j' ≫ M.heart.ι ≫ Ψ) := by
    rw [← Category.assoc, hj', hjΨ]
    exact isFullyFaithful_nerveMap
      ((isProjective A).fullyFaithfulι.ofIso (degreeZeroComplexHomologyIso A).symm)
  have := M.quasicategory
  rw [← hj']
  exact (hj''.of_comp hι).comp (isFullyFaithful_fullSubcategory_ι _)

/-- The inclusion of the projective objects in degree zero preserves finite coproducts in the
homotopy category. -/
theorem IsDegreeZeroInclusion.preservesFiniteCoproducts (hj : M.IsDegreeZeroInclusion j) :
    PreservesFiniteCoproducts (mapHomotopyCategory j) := by
  obtain ⟨F, _, _, -, -, -, hF⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  have h : mapHomotopyCategory j ⋙ F = nerveHomotopyCategoryFunctor _ ⋙
      HomologicalComplex.single _ (.down ℤ) 0 ⋙ HomotopyCategory.quotient _ _ :=
    hj.mapHomotopyCategory_comp_eq (E := (boundedBelow _).ι ⋙ HomotopyCategory.quotient _ _) hF
  have : PreservesFiniteCoproducts (mapHomotopyCategory j ⋙ F) := h ▸ inferInstance
  exact ⟨fun n ↦ preservesColimitsOfShape_of_reflects_of_preserves (mapHomotopyCategory j) F⟩

end HigherAlgebra.DGCategory.NerveModel
