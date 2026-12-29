module

public import HigherAlgebra.Limits.ArrowKanExtension
public import HigherAlgebra.Limits.SquareFamilies
public import HigherAlgebra.Pointed.CofiberSequences
public import HigherToposTheory.Chapter5.AdjunctionUnit
import HigherAlgebra.Fibrations.CylinderLifting
import HigherAlgebra.Pointed.InitialFinal
import HigherAlgebra.Quasicategory.ArrowAdjunctionUnit
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-!
# The cofiber functor is a left adjoint

Let `C` be a pointed quasicategory. A section `s` of the top edge of cofiber sequences gives a
cofiber functor on the arrows of `C`. Let `G` send an object `x` to an arrow `0 ⟶ x`, in a way that
is a strict section of the target. We show that the cofiber functor is left adjoint to `G`, and we
describe the units.

The bottom edge of the cofiber sequence of `f` and the value of `G` at the cofiber of `f` are both
arrows from a zero object with the same target. Such arrows are the left Kan extensions of their
targets, so a homotopy over the target joins the two. It changes the chosen cofiber sequences into
squares that end in `G`, and these squares are the components of a transformation from the identity.
All of them are pushouts, so the transformation is a unit.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Limits
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open LeanFormalizations.Quasicategories (IsPointed IsZero arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}}

/-- The cofiber functor of a choice `s` of cofiber sequences: the vertex 11 of the square. -/
@[expose] noncomputable def cofiberFunctor
    (s : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofiberSequences C : SSet.{u})) :
    (ihom (Δ[1] : SSet.{u})).obj C ⟶ C :=
  s ≫ (cofiberSequences C).ι ≫ evalAtVertex (squareShapeVertex 1 1) C

/-- A transformation from the identity of arrows to `cofiberFunctor s ≫ G` is given by cofiber
sequences if its squares are homotopic to the squares of `s`, by a homotopy that is constant on the
top edges and on the right edges. -/
@[expose] def IsCofiberUnit
    (s : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofiberSequences C : SSet.{u}))
    {G : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (η : AdjunctionUnitTransformation (cofiberFunctor s) G) : Prop :=
  ∃ H : SSet.Homotopy (s ≫ (cofiberSequences C).ι) (squaresOfHomotopy η.h),
    H.h ≫ (pre ι₀).app C = fst _ _ ∧
      H.h ≫ rightEdge C = fst _ _ ≫ s ≫ (cofiberSequences C).ι ≫ rightEdge C

variable [C.Quasicategory]

/-- In a pointed quasicategory, an arrow is a left Kan extension of its target exactly when its
source is a zero object. -/
theorem isPointwiseLeftKan_targetVertex_iff_isZero (hC : IsPointed C)
    (g : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPointwiseLeftKan targetVertex g ↔
      IsZero C (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [isPointwiseLeftKan_targetVertex_iff]
  refine ⟨fun h => ?_, fun h => h.1⟩
  obtain ⟨o, ho⟩ := hC
  obtain ⟨e, he₁, he₀⟩ := ho.1.exists_hom (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  exact isZero_initial_of_final_to_initial h ho.2 e he₁ he₀

/-- The full simplicial subset of arrows on the left Kan extensions of their targets. -/
@[expose] def arrowsFromZero (C : SSet.{u}) : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  HigherToposTheory.fullSubcategory _ fun g => IsPointwiseLeftKan targetVertex
    ((functionSpaceVertexEquiv _ C).symm (HomotopyCategory.objEquiv g))

/-- In a pointed quasicategory, the target is a trivial Kan fibration on the arrows that are left
Kan extensions of their targets. -/
theorem trivialKanFibrations_arrowsFromZero (hC : IsPointed C) :
    trivialKanFibrations ((arrowsFromZero C).ι ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) C) := by
  obtain ⟨o, ho⟩ := hC
  refine trivialKanFibrations_evalAtVertex_one ⟨o, ho.1⟩ fun g => ?_
  change IsPointwiseLeftKan targetVertex
    ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C g)) ↔ _
  rw [Equiv.symm_apply_apply]

omit [C.Quasicategory] in
/-- A section of a trivial Kan fibration on a full subcategory is fully faithful. -/
private theorem isFullyFaithful_of_section {D : SSet.{u}} [D.Quasicategory]
    {P : ObjectProperty D.HomotopyCategory} {e : D ⟶ C} (G : C ⟶ D)
    (hG : ∀ x : C _⦋0⦌, P (HomotopyCategory.mk (G.app _ x))) (hGe : G ≫ e = 𝟙 C)
    (hP : trivialKanFibrations ((HigherToposTheory.fullSubcategory D P).ι ≫ e)) :
    SimplicialMap.IsFullyFaithful G := by
  have : (HigherToposTheory.fullSubcategory D P : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  let G' : C ⟶ (HigherToposTheory.fullSubcategory D P : SSet.{u}) :=
    Subcomplex.lift G (range_le_fullSubcategory_of_vertices _ _ hG)
  have hP' : SimplicialMap.IsCategoricalEquivalence
      ((HigherToposTheory.fullSubcategory D P).ι ≫ e) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms]))
  have hG' : SimplicialMap.IsCategoricalEquivalence G' :=
    SimplicialMap.IsCategoricalEquivalence.of_postcomp hP' (by
      rw [Subcomplex.lift_ι_assoc, hGe]
      exact SimplicialMap.IsCategoricalEquivalence.id C)
  exact ((SimplicialMap.isGeometricEquivalence_iff G').1 hG').1.comp
    (isFullyFaithful_fullSubcategory_ι P)

private theorem isZero_app_evalAtVertex_zero (hC : IsPointed C) {A : SSet.{u}}
    {G : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {x : A _⦋0⦌}
    (hG : IsPointwiseLeftKan targetVertex
      ((functionSpaceVertexEquiv _ C).symm (G.app (op ⦋0⦌) x))) :
    IsZero C ((arrowEndpoint C 0).app (op ⦋0⦌) (G.app (op ⦋0⦌) x)) := by
  have h := (isPointwiseLeftKan_targetVertex_iff_isZero hC _).1 hG
  rwa [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at h

section Adjunction

variable {s : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofiberSequences C : SSet.{u})}
  {G : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C}

omit [C.Quasicategory] in
private theorem isCofiberSequence_app (f : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    IsCofiberSequence ((functionSpaceVertexEquiv _ C).symm
      ((s ≫ (cofiberSequences C).ι).app (op ⦋0⦌) f)) :=
  (mem_fullSubcategory_obj_zero _ _).1 (s.app _ f).2

omit [C.Quasicategory] in
private theorem isZero_app_squareShapeVertex_zero_one
    (f : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    IsZero C (((s ≫ (cofiberSequences C).ι) ≫ evalAtVertex (squareShapeVertex 0 1) C).app
      (op ⦋0⦌) f) := by
  have h := (isCofiberSequence_app (s := s) f).1
  rwa [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at h

/-- Let `s` be a section of the top edge of cofiber sequences, and let `G` be a section of the
target of arrows whose values are left Kan extensions of their targets. Then every transformation
given by cofiber sequences is a unit. -/
theorem IsCofiberUnit.isUnit (hC : IsPointed C) (hs : s ≫ topEdge C = 𝟙 _)
    (hG : G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C = 𝟙 C)
    (hG₀ : ∀ x : C _⦋0⦌, IsPointwiseLeftKan targetVertex
      ((functionSpaceVertexEquiv _ C).symm (G.app (op ⦋0⦌) x)))
    {η : AdjunctionUnitTransformation (cofiberFunctor s) G} (hη : IsCofiberUnit s η) :
    η.IsUnit := by
  obtain ⟨H, h₁, h₂⟩ := hη
  refine Quasicategory.isUnit_of_isPushoutSquare
    (isFullyFaithful_of_section G hG₀ hG (trivialKanFibrations_arrowsFromZero hC))
    (fun z => (isZero_app_evalAtVertex_zero hC (hG₀ z)).2) η fun f => ?_
  rw [← functionSpaceVertexEquiv_symm_squaresOfHomotopy]
  refine isPushoutSquare_of_homotopy H ?_ ?_ f (isZero_app_squareShapeVertex_zero_one f).2 ?_
    (isCofiberSequence_app f).2
  · change _ = fst _ _ ≫ s ≫ topEdge C
    rw [h₁, hs, Category.comp_id]
  · rw [h₂, Category.assoc]
  · rw [squaresOfHomotopy_evalAtVertex, reassoc_of% η.h₁]
    exact (isZero_app_evalAtVertex_zero hC (hG₀ _)).2

/-- Let `s` be a section of the top edge of cofiber sequences, and let `G` be a section of the
target of arrows whose values are left Kan extensions of their targets. Then some transformation
from the identity to `cofiberFunctor s ≫ G` is given by cofiber sequences. -/
theorem exists_isCofiberUnit (hC : IsPointed C) (hs : s ≫ topEdge C = 𝟙 _)
    (hG : G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C = 𝟙 C)
    (hG₀ : ∀ x : C _⦋0⦌, IsPointwiseLeftKan targetVertex
      ((functionSpaceVertexEquiv _ C).symm (G.app (op ⦋0⦌) x))) :
    ∃ η : AdjunctionUnitTransformation (cofiberFunctor s) G, IsCofiberUnit s η := by
  let σ := s ≫ (cofiberSequences C).ι
  -- The bottom edges of the cofiber sequences and the values of `G`, as arrows from a zero object.
  let b : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (arrowsFromZero C : SSet.{u}) :=
    Subcomplex.lift (σ ≫ (pre ι₁).app C) (range_le_fullSubcategory_of_vertices _ _ fun f => by
      refine (isPointwiseLeftKan_targetVertex_iff_isZero hC _).2 ?_
      rw [← evalAtVertex_app_functionSpaceVertexEquiv]
      exact ((functionSpaceVertexEquiv _ C).apply_symm_apply _).symm ▸
        isZero_app_squareShapeVertex_zero_one f)
  let F : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (arrowsFromZero C : SSet.{u}) :=
    Subcomplex.lift (cofiberFunctor s ≫ G)
      (range_le_fullSubcategory_of_vertices _ _ fun f => hG₀ _)
  have hb : b ≫ (arrowsFromZero C).ι = σ ≫ (pre ι₁).app C := Subcomplex.lift_ι _ _
  have hF : F ≫ (arrowsFromZero C).ι = cofiberFunctor s ≫ G := Subcomplex.lift_ι _ _
  have hbF : b ≫ (arrowsFromZero C).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C =
      F ≫ (arrowsFromZero C).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C := by
    rw [reassoc_of% hb, reassoc_of% hF, hG, Category.comp_id]
    rfl
  obtain ⟨k, hk₀, hk₁, hk⟩ := Fibrations.exists_cylinder_lift_of_trivialKanFibrations
    (trivialKanFibrations_arrowsFromZero hC) hbF
  obtain ⟨η, H, h₁, h₂⟩ := exists_homotopy_of_bottomEdge σ
    ((Category.assoc _ _ _).trans hs) (g := cofiberFunctor s ≫ G) (k ≫ (arrowsFromZero C).ι)
    (by rw [reassoc_of% hk₀, hb]) (by rw [reassoc_of% hk₁, hF]) (by
      change (k ≫ (arrowsFromZero C).ι) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C =
        _ ≫ _ ≫ (k ≫ (arrowsFromZero C).ι) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C
      rw [Category.assoc, hk]
      exact congrArg (fst _ _ ≫ ·) (ι₀_fst_assoc _ _).symm)
  exact ⟨η, H, h₁.trans (Category.comp_id _), h₂.trans (by rw [Category.assoc])⟩

/-- In a pointed quasicategory, let `s` be a section of the top edge of cofiber sequences. Then the
cofiber functor of `s` is left adjoint to every section `G` of the target of arrows whose values are
left Kan extensions of their targets. -/
theorem isQuasicategoryLeftAdjoint_cofiberFunctor (hC : IsPointed C) (hs : s ≫ topEdge C = 𝟙 _)
    (hG : G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C = 𝟙 C)
    (hG₀ : ∀ x : C _⦋0⦌, IsPointwiseLeftKan targetVertex
      ((functionSpaceVertexEquiv _ C).symm (G.app (op ⦋0⦌) x))) :
    IsQuasicategoryLeftAdjoint (cofiberFunctor s) G := by
  obtain ⟨η, hη⟩ := exists_isCofiberUnit hC hs hG hG₀
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨η, hη.isUnit hC hs hG hG₀⟩

end Adjunction

end HigherAlgebra.Pointed
