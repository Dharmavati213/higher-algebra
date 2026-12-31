module

public import HigherAlgebra.FiniteSpaces.Defs
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Excision.Reduction
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Quasicategories.Triangles
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.CompactArrowObjects
-- `upperLeftCorner` is not exposed, and the lemma that computes it is private.
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.SaturatedPushoutSquares
import HigherToposTheory.Chapter6.SpacesDisjointCoproducts
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PresheafHomotopyDimension

/-!
# The arrow from the zero-sphere to the point

The zero-sphere is the pushout of two points over the empty space, with one of the points as base
point. We show that it is not a final object, so that an arrow from the zero-sphere to a final
pointed finite space is a monomorphism of simplicial sets. We also show that such an arrow exists.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open LeanFormalizations.Quasicategories (IsFinal IsInitial arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.FiniteSpaces

/-- An arrow with different endpoints is a monomorphism. -/
theorem mono_of_app_ne {S : SSet.{u}} (α : (Δ[1] : SSet.{u}) ⟶ S)
    (h : α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
      α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) : Mono α := by
  have hv : Function.Injective (α.app (op ⦋0⦌)) := by
    intro v w hvw
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hvw h
    · exact absurd hvw.symm h
    · rfl
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [mono_iff_injective]
  intro x y hxy
  refine stdSimplex.ext _ _ fun k ↦ ?_
  have := hv (a₁ := (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op x)
    (a₂ := (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op y) (by
      have h (z) := ConcreteCategory.congr_hom
        (α.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op) z
      exact (h x).trans ((congrArg _ hxy).trans (h y).symm))
  exact congrArg (fun w : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ w 0) this

private theorem isIso_homMk_of_isFinal {C : SSet.{u}} [C.Quasicategory]
    {e : (Δ[1] : SSet.{u}) ⟶ C} {x y : C _⦋0⦌} (he : Quasicategories.IsArrow e x y)
    (hx : IsFinal C x) (hy : IsFinal C y) : IsEquivalenceEdge e := by
  obtain ⟨a, rfl⟩ := he.exists_edge
  rw [EdgeClass.isEquivalenceEdge_edge_iff]
  obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy).isTerminal_homotopyCategory
  exact isIso_of_isTerminal tx ty _

/-- In a pullback square whose other corners are final, the first corner is final. -/
private theorem isFinal_of_isPullbackSquare {C : SSet.{u}} [C.Quasicategory]
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    (h10 : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h01 : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)))
    (h11 : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) := by
  have h := (isPullbackSquare_iff_isEquivalenceEdge_ι₀ σ
    (isIso_homMk_of_isFinal ⟨rfl, rfl⟩ h01 h11)).1 hσ
  obtain ⟨a, ha⟩ := Quasicategories.IsArrow.exists_edge (f := SSet.ι₀ ≫ σ)
    (x := σ.app (op ⦋0⦌) (squareShapeVertex 0 0))
    (y := σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ⟨rfl, rfl⟩
  rw [← ha, EdgeClass.isEquivalenceEdge_edge_iff] at h
  exact (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (asIso (HomotopyCategory.homMk a))).2
      ((SimplicialMap.isHFinal_iff_isFinal _).2 h10))

/-- An initial space is not final. -/
private theorem not_isFinal_of_isInitial {x : spaces.{u} _⦋0⦌} (hx : IsInitial spaces.{u} x) :
    ¬ IsFinal spaces.{u} x := fun h ↦
  not_hasHomotopyDimensionLE_bot_spaces h ((hasHomotopyDimensionLE_bot_iff h).2 fun y ↦ by
    obtain ⟨e, h₁, h₀⟩ := hx.exists_hom y
    exact ⟨Edge.mk e h₁ h₀⟩)

/-- The coproduct of two points is not a final object of the finite spaces. -/
theorem not_isFinal_of_isPushoutSquare
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (finiteSpaces.{u} : SSet.{u + 1})}
    (hσ : IsPushoutSquare σ)
    (h00 : IsInitial _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
    (h10 : IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h01 : IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) :
    ¬ IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
  intro h11
  have : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  have hι := (preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts
    admitsFiniteColimits_finiteSpaces _).1 preservesFiniteColimits_finiteSpaces_ι
  have hfin {x : (finiteSpaces.{u} : SSet.{u + 1}) _⦋0⦌} (hx : IsFinal _ x) :
      IsFinal spaces.{u} (finiteSpaces.{u}.ι.app (op ⦋0⦌) x) := by
    have ht : IsFiniteSpace (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})) :=
      colimitClosure_app onePointSpaceVertex (stdSimplex.obj₀Equiv.symm 0)
    let t : (finiteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
      ⟨_, (mem_fullSubcategory_obj_zero IsFiniteSpace _).2 ht⟩
    have ht' : IsFinal _ t := isFinal_of_isFullyFaithful
      (isFullyFaithful_fullSubcategory_ι IsFiniteSpace) (x := t) isFinal_onePointSpace
    have h := Excision.isHFinal_image_iff finiteSpaces.{u}.ι
      ((SimplicialMap.isHFinal_iff_isFinal t).2 ht') ((SimplicialMap.isHFinal_iff_isFinal x).2 hx)
    exact (SimplicialMap.isHFinal_iff_isFinal _).1
      (h.1 ((SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_onePointSpace))
  have hi : IsInitial spaces.{u} ((σ ≫ finiteSpaces.{u}.ι).app (op ⦋0⦌) (squareShapeVertex 0 0)) :=
    hι.1 _ h00
  have hi' : IsInitial spaces.{u}
      (DisjointCoproductPullback.upperLeftCorner (σ ≫ finiteSpaces.{u}.ι)) := by
    rwa [DisjointCoproductPullback.upperLeftCorner, stdSimplex.δ_one_eq_const,
      show CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = SSet.const (squareShapeVertex 0 0) from rfl,
      SSet.const_comp, SSet.yonedaEquiv_const]
  refine not_isFinal_of_isInitial hi (isFinal_of_isPullbackSquare
    (spaces_hasDisjointCoproducts_original _ hi' ?_) (hfin h10) (hfin h01) (hfin h11))
  rw [IsPushoutSquare, ← Category.assoc]
  exact hι.2 _ hσ

/-- An arrow of finite spaces with final source is a pointed finite space. -/
private theorem exists_pointedFiniteSpace
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (finiteSpaces.{u} : SSet.{u + 1}))
    (he : IsFinal _ (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :
    ∃ s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌,
      (functionSpaceVertexEquiv _ _).symm s.1 = e := by
  refine ⟨⟨functionSpaceVertexEquiv _ _ e, ?_⟩, Equiv.symm_apply_apply _ _⟩
  rw [pointedFiniteSpaces, pointedObjects_eq_fullSubcategory, mem_fullSubcategory_obj_zero,
    stronglyFinal_iff_isFinal, mapHomotopyCategory_obj_mk, arrowEndpoint_eq_evalAtVertex,
    evalAtVertex_functionSpaceVertexEquiv]
  exact he

/-- There is an arrow from the zero-sphere to a final pointed finite space. -/
theorem exists_zeroSphere_arrow :
    ∃ α : (Δ[1] : SSet.{u + 1}) ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1}),
      (∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (finiteSpaces.{u} : SSet.{u + 1}),
        IsPushoutSquare σ ∧
        IsInitial _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ∧
        IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) (finiteSpaces.{u} : SSet.{u + 1})).symm
          (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1 = squareRightEdge σ) ∧
      IsFinal _ (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  have : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  obtain ⟨⟨i, hi⟩, hp⟩ := (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).1
    admitsFiniteColimits_finiteSpaces.{u}
  obtain ⟨t, ht⟩ := exists_isFinal_finiteSpaces.{u}
  obtain ⟨z, hz⟩ := isPointed_pointedFiniteSpaces.{u}
  obtain ⟨f, hf₁, hf₀⟩ := hi.exists_hom t
  have hf := Quasicategories.isArrow_edge (Edge.mk f hf₁ hf₀)
  obtain ⟨σ, hσ, hσ₁, hσ₂⟩ := SaturatedPushoutSquares.exists_isPushoutSquare hp
    (SSet.yonedaEquiv.symm f) (SSet.yonedaEquiv.symm f) rfl
  have h00 : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = i := by
    rw [← hf.1]
    exact congrArg (fun g ↦ g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hσ₁
  have h10 : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = t := by
    rw [← hf.2]
    exact congrArg (fun g ↦ g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hσ₁
  have h01 : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = t := by
    rw [← hf.2]
    exact congrArg (fun g ↦ g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hσ₂
  obtain ⟨s, hs⟩ := exists_pointedFiniteSpace (squareRightEdge σ)
    (show IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) from h10 ▸ ht)
  obtain ⟨g, hg₁, hg₀⟩ := hz.2.exists_hom s
  obtain ⟨α, hα₀, hα₁⟩ : ∃ α : (Δ[1] : SSet.{u + 1}) ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1}),
      Quasicategories.IsArrow α s z := ⟨_, Quasicategories.isArrow_edge (Edge.mk g hg₁ hg₀)⟩
  refine ⟨α, ⟨σ, hσ, h00 ▸ hi, h10 ▸ ht, h01 ▸ ht, ?_⟩, hα₁ ▸ hz.2⟩
  rw [hα₀, hs]

end HigherAlgebra.FiniteSpaces
